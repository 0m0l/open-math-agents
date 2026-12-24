import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H3_R1
import Mathlib

-- Analytic input: add the local count to the critical-line estimates of R1.H2.R2.H2.
-- Credit: @wholien (combination and absorption of the logarithm)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076376ebd09e3504c2f18f81a4149753492e4437/proofs/DensityHypothesis.guth_maynard_zero_density.R1.H2.R1.H1.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/076376ebd09e3504c2f18f81a4149753492e4437/reductions/DensityHypothesis.guth_maynard_zero_density.R1.H2.R1.H1.R1.lean
-- The second source supplies the Euler–Maclaurin, local zero count and Weyl sections.

/-
# Reduction for Huxley's zero-density bound on [4/5, 9/10]

Factors OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R1.H1 into:
- H1: Ingham's fourth moment bound for zeta(1/2 + it) on [0, T],
- H2: Huxley's large values theorem for Dirichlet polynomials on [T, 2*T],
and proves H1 -> H2 -> target using elementary Weyl subconvexity, zero detection,
local zero count, fourth-moment Type II bound on [4/5, 5/6], Weyl Type II elimination
on (5/6, 9/10], Phragmen-Lindelof beta-shift, and integer power raising.

Reuses Euler-Maclaurin, local zero count, Gaussian mollifier zero detection,
and zero-count box bookkeeping from merged R1.H1 (@jarrettbranch, @Oceanswave):
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/DensityHypothesis.guth_maynard_zero_density.R1.H1.lean
Also adapts divisor-count and Phragmen-Lindelof beta-shift structure from R2.H2.R1 (S. McColm):
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.lean
-/

-- Reduction of DensityHypothesis.guth_maynard_zero_density.R1.H2.R1.H1
-- Credit: @ordinarybob
section FourthMoment
open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

namespace RiemannZeta

private noncomputable def sawtoothTail (N : ℕ) (t : ℝ) : ℂ :=
  if (N : ℝ) ≤ t then ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) else 0

private lemma norm_sawtoothTail_le (N : ℕ) (t : ℝ) : ‖sawtoothTail N t‖ ≤ 1 := by
  dsimp only [sawtoothTail]
  split_ifs with h
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le
      (le_trans (Nat.cast_nonneg N) h)))]
    have hlt := Nat.lt_floor_add_one t
    linarith
  · simp

private lemma measurable_sawtoothTail (N : ℕ) : Measurable (sawtoothTail N) := by
  change Measurable (fun t : ℝ ↦ if (N : ℝ) ≤ t then ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) else 0)
  refine Measurable.ite measurableSet_Ici ?_ measurable_const
  have hfloor : Measurable (fun t : ℝ ↦ (⌊t⌋₊ : ℝ)) :=
    (measurable_from_top.comp Nat.measurable_floor)
  exact Complex.continuous_ofReal.measurable.comp (measurable_id.sub hfloor)

private lemma locallyIntegrableOn_sawtoothTail (N : ℕ) :
    LocallyIntegrableOn (sawtoothTail N) (Set.Ioi 0) volume := by
  have hconst : LocallyIntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 0) volume :=
    locallyIntegrableOn_const 1
  refine hconst.mono (measurable_sawtoothTail N).aestronglyMeasurable ?_
  filter_upwards with t
  simpa using norm_sawtoothTail_le N t

private lemma integral_Ioi_sawtooth_eq_mellin {N : ℕ} (hN : 1 ≤ N) (s : ℂ) :
    ∫ t in Set.Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
      mellin (sawtoothTail N) (-s) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hEq : Set.EqOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 1) • sawtoothTail N t)
      ((Set.Ici (N : ℝ)).indicator fun t ↦
        ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Set.Ioi 0) := by
    intro t _
    dsimp only [sawtoothTail]
    by_cases h : (N : ℝ) ≤ t
    · simp only [Set.indicator_of_mem (Set.mem_Ici.mpr h), h, ↓reduceIte, smul_eq_mul, mul_comm,
        neg_add']
    · have hnot : t ∉ Set.Ici (N : ℝ) := fun ht ↦ h ht
      simp only [Set.indicator_of_notMem hnot, h, ↓reduceIte, smul_zero]
  rw [mellin, setIntegral_congr_fun measurableSet_Ioi hEq,
    setIntegral_indicator measurableSet_Ici,
    Set.inter_eq_right.mpr (Set.Ici_subset_Ioi.mpr hNpos), integral_Ici_eq_integral_Ioi]

private lemma differentiableOn_sawtooth_integral {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦
        ∫ t in Set.Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | 0 < s.re} := by
  intro s hs
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hO_inf : sawtoothTail N =O[atTop] fun t : ℝ ↦ t ^ (-(0 : ℝ)) :=
    Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun t ↦ by
      simpa using norm_sawtoothTail_le N t)
  have hO_zero :
      sawtoothTail N =O[𝓝[>] (0 : ℝ)] fun t : ℝ ↦ t ^ (-((-s.re - 1) : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [Ioo_mem_nhdsGT hNpos] with t ht
    have hlt : ¬ (N : ℝ) ≤ t := not_le.mpr ht.2
    simp [sawtoothTail, hlt]
  have hmellin : DifferentiableAt ℂ (fun z : ℂ ↦ mellin (sawtoothTail N) (-z)) s :=
    (mellin_differentiableAt_of_isBigO_rpow (a := (0 : ℝ)) (b := -s.re - 1)
      (locallyIntegrableOn_sawtoothTail N) hO_inf (by simpa using hs) hO_zero
      (by simp only [neg_re]; linarith)).comp s differentiableAt_id.neg
  simp_rw [integral_Ioi_sawtooth_eq_mellin hN]
  exact hmellin.differentiableWithinAt

private lemma aestronglyMeasurable_ofReal_cpow_Ioi {N : ℕ} (hN : 1 ≤ N) (c : ℂ) :
    AEStronglyMeasurable (fun t : ℝ ↦ (t : ℂ) ^ c) (volume.restrict (Set.Ioi (N : ℝ))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  intro t ht
  exact (Complex.continuousAt_ofReal_cpow_const t c
    (Or.inr (hNpos.trans ht).ne')).continuousWithinAt

private lemma integrableOn_sawtooth_mul_cpow {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      (Set.Ioi (N : ℝ)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(s.re + 1))) (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hNpos
  refine hdom.mono' ?_ ?_
  · have hm : Measurable (fun t : ℝ ↦ ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        (measurable_id.sub (measurable_from_top.comp Nat.measurable_floor))
    exact hm.aestronglyMeasurable.mul (aestronglyMeasurable_ofReal_cpow_Ioi hN (-(s + 1)))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := hNpos.trans ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
      Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
    simp only [neg_re, add_re, one_re]
    have hlt : t - (⌊t⌋₊ : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one t]
    exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _) hlt

private lemma integral_Ioi_cpow_eq {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    ∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s) = (N : ℂ) ^ (1 - s) / (s - 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have h1 : (-(s.re)) < -1 := by linarith
  have hint : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Set.Ioi (N : ℝ)) := by
    refine (integrableOn_Ioi_rpow_of_lt h1 hNpos).mono'
      (aestronglyMeasurable_ofReal_cpow_Ioi hN (-s)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (hNpos.trans ht)]
    simp
  have hlim : Tendsto (fun R : ℝ ↦ ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s)) atTop
      (𝓝 (∫ t in Set.Ioi (N : ℝ), (t : ℂ) ^ (-s))) :=
    intervalIntegral_tendsto_integral_Ioi (N : ℝ) hint tendsto_id
  have heval : ∀ᶠ R : ℝ in atTop,
      ∫ t in (N : ℝ)..R, (t : ℂ) ^ (-s) =
        ((R : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) := by
    filter_upwards [eventually_ge_atTop (N : ℝ)] with R hR
    have hF : ∀ t ∈ Set.uIcc (N : ℝ) R,
        HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (1 - s) / (1 - s)) ((t : ℂ) ^ (-s)) t := by
      intro t ht
      rw [Set.uIcc_of_le hR] at ht
      have ht_pos : 0 < t := hNpos.trans_le ht.1
      have hne : -s ≠ -1 := fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith
      have hd := hasDerivAt_ofReal_cpow_const' ht_pos.ne' hne
      simpa only [show -s + 1 = 1 - s by ring] using hd
    have hcont : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-s)) volume (N : ℝ) R := by
      refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      rw [Set.uIcc_of_le hR] at ht
      have ht_pos : 0 < t := hNpos.trans_le ht.1
      exact ((Complex.continuousAt_ofReal_cpow_const t (-s)
        (Or.inr ht_pos.ne')).continuousWithinAt)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hcont]
    simp only [Complex.ofReal_natCast]
    ring
  have hlim2 : Tendsto (fun R : ℝ ↦ ((R : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s)) atTop
      (𝓝 ((N : ℂ) ^ (1 - s) / (s - 1))) := by
    have hR0 : Tendsto (fun R : ℝ ↦ (R : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hre : (1 - s).re < 0 := by simp; linarith
      refine (tendsto_rpow_neg_atTop (neg_pos.mpr hre)).congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hR, neg_neg]
    have hlim' := (hR0.sub_const ((N : ℂ) ^ (1 - s))).div_const (1 - s)
    convert hlim' using 2
    have hne : s - 1 ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [h] at hs
    have hne' : 1 - s ≠ 0 := sub_ne_zero.mpr fun h ↦ by simp [← h] at hs
    field_simp [hne, hne']
    ring
  exact tendsto_nhds_unique hlim (hlim2.congr' (heval.mono fun _ h ↦ h.symm))

theorem riemannZeta_eq_sum_add_div_sub_mul_integral {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      (∑ n ∈ Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
        s * ∫ t in Set.Ioi (N : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set RHS : ℂ → ℂ := fun z ↦
    (z - 1) * (∑ n ∈ Icc 1 N, (n : ℂ) ^ (-z)) + (N : ℂ) ^ (1 - z) -
      (z - 1) * z * ∫ t in Set.Ioi (N : ℝ),
        ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const continuous_re
  have hRHS_an : AnalyticOnNhd ℂ RHS {z : ℂ | 0 < z.re} := by
    refine DifferentiableOn.analyticOnNhd ?_ hopen
    have hsum_d : Differentiable ℂ (fun z : ℂ ↦ ∑ n ∈ Icc 1 N, (n : ℂ) ^ (-z)) := by
      refine Differentiable.fun_sum fun n hn ↦ ?_
      have hn0 : (n : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
      exact (differentiable_id.neg).const_cpow (Or.inl hn0)
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hNpow : Differentiable ℂ (fun z : ℂ ↦ (N : ℂ) ^ (1 - z)) :=
      (differentiable_const 1 |>.sub differentiable_id).const_cpow (Or.inl hN0)
    exact (((differentiable_id.sub_const 1).mul hsum_d).add hNpow).differentiableOn.sub
      ((((differentiable_id.sub_const 1).mul differentiable_id).differentiableOn).mul
        (differentiableOn_sawtooth_integral hN))
  have hZ_an : AnalyticOnNhd ℂ riemannZeta₁ {z : ℂ | 0 < z.re} :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hopen
  have heq : RHS =ᶠ[𝓝 2] riemannZeta₁ := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_re] at hz; linarith

    have hO1 : (fun n : ℕ ↦ ∑ k ∈ Icc 1 n, (1 : ℂ)) =O[atTop]
        fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
      refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun n ↦ ?_)
      simp
    have hL1 : riemannZeta z =
        z * ∫ t in Set.Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
      have h := LSeries_eq_mul_integral (1 : ℕ → ℂ) (r := 1) zero_le_one hz
        (LSeriesSummable_one_iff.mpr hz) hO1
      rw [LSeries_one_eq_riemannZeta hz] at h
      rw [h]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      simp
    have hfloor_int :
        IntegrableOn (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) (Set.Ioi 1) := by
      refine (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re < -1) zero_lt_one).mono' ?_ ?_
      · have hm : Measurable (fun t : ℝ ↦ (⌊t⌋₊ : ℂ)) :=
          Complex.continuous_ofReal.measurable.comp
            (measurable_from_top.comp Nat.measurable_floor)
        exact hm.aestronglyMeasurable.mul (by simpa using aestronglyMeasurable_ofReal_cpow_Ioi (N := 1) le_rfl (-(z + 1)))
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht_pos : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, Complex.norm_natCast, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        simp only [neg_re, add_re, one_re]
        calc (⌊t⌋₊ : ℝ) * t ^ (-(z.re + 1))
            ≤ t * t ^ (-(z.re + 1)) :=
              mul_le_mul_of_nonneg_right (Nat.floor_le ht_pos.le) (Real.rpow_nonneg ht_pos.le _)
          _ = t ^ (-z.re) := by
              rw [show -z.re = 1 + -(z.re + 1) by ring, Real.rpow_add ht_pos, Real.rpow_one]
    have hsplit : ∫ t in Set.Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
        (∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) +
        (∫ t in Set.Ioi (N : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) := by
      have hunion : Set.Ioi (1 : ℝ) = Set.Ioc (1 : ℝ) (N : ℝ) ∪ Set.Ioi (N : ℝ) :=
        (Set.Ioc_union_Ioi_eq_Ioi (by exact_mod_cast hN)).symm
      rw [hunion, setIntegral_union (Set.Ioc_disjoint_Ioi_same) measurableSet_Ioi
        (hfloor_int.mono_set (Set.Ioc_subset_Ioi_self))
        (hfloor_int.mono_set (Set.Ioi_subset_Ioi (by exact_mod_cast hN)))]

    have hfin :
        z * ∫ t in Set.Ioc (1 : ℝ) (N : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
          (∑ n ∈ Icc 1 N, (n : ℂ) ^ (-z)) - (N : ℂ) ^ (1 - z) := by
      have hrec : ∀ M : ℕ, 1 ≤ M →
          z * ∫ t in (1 : ℝ)..(M : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
            (∑ n ∈ Icc 1 M, (n : ℂ) ^ (-z)) - (M : ℂ) ^ (1 - z) := by
        intro M hM
        induction M with
        | zero => omega
        | succ k ih =>
          rcases eq_or_ne k 0 with rfl | hk0
          · simp
          · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
            have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk1
            have hstep : ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ),
                (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
                (k : ℂ) * ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(z + 1)) := by
              rw [Nat.cast_succ, ← intervalIntegral.integral_const_mul]
              rw [intervalIntegral.integral_of_le (by linarith),
                intervalIntegral.integral_of_le (by linarith)]
              have hae :
                  ∀ᵐ (t : ℝ) ∂(volume.restrict (Set.Ioc (k : ℝ) ((k : ℝ) + 1))),
                    (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
                      (k : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
                have hne_pt : ({(k : ℝ) + 1} : Set ℝ)ᶜ ∈ ae volume :=
                  compl_mem_ae_iff.mpr (measure_singleton _)
                filter_upwards [ae_restrict_mem measurableSet_Ioc,
                  ae_restrict_of_ae hne_pt] with t ht hneq
                have hlt : t < (k : ℝ) + 1 := lt_of_le_of_ne ht.2 hneq
                have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (by linarith [ht.1])).mpr
                  ⟨ht.1.le, hlt⟩
                rw [hfl]
              exact integral_congr_ae hae
            have hpow_int : z * ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(z + 1)) =
                (k : ℂ) ^ (-z) - ((k : ℂ) + 1) ^ (-z) := by
              have hF : ∀ t ∈ Set.uIcc (k : ℝ) ((k : ℝ) + 1),
                  HasDerivAt (fun x : ℝ ↦ -((x : ℂ) ^ (-z)) / z)
                    ((t : ℂ) ^ (-(z + 1))) t := by
                intro t ht
                rw [Set.uIcc_of_le (by linarith)] at ht
                have ht_pos : 0 < t := hk_pos.trans_le ht.1
                have hne : -(z + 1) ≠ -1 := fun h ↦ hz0 (by linear_combination -h)
                have hd := hasDerivAt_ofReal_cpow_const' ht_pos.ne' hne
                convert hd using 1
                ext x
                rw [show -(z + 1) + 1 = -z by ring, div_neg, neg_div]
              have hci : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-(z + 1))) volume
                  (k : ℝ) ((k : ℝ) + 1) := by
                refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
                rw [Set.uIcc_of_le (by linarith)] at ht
                exact (Complex.continuousAt_ofReal_cpow_const t (-(z + 1))
                  (Or.inr (hk_pos.trans_le ht.1).ne')).continuousWithinAt
              rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci]
              have hcast : (((k : ℝ) + 1 : ℝ) : ℂ) = (k : ℂ) + 1 := by push_cast; ring
              rw [hcast, Complex.ofReal_natCast]
              field_simp [hz0]
              ring
            have hint1 : IntervalIntegrable
                (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)))
                volume (1 : ℝ) (k : ℝ) :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast hk1)).mpr
                (hfloor_int.mono_set Set.Ioc_subset_Ioi_self)
            have hint2 : IntervalIntegrable
                (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1))) volume
                (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
              (intervalIntegrable_iff_integrableOn_Ioc_of_le (by push_cast; linarith)).mpr
                (hfloor_int.mono_set fun t ht ↦ by
                  have : (1 : ℝ) ≤ k := by exact_mod_cast hk1
                  exact lt_of_le_of_lt this ht.1)
            have hassoc :
                z * ((k : ℂ) * ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(z + 1))) =
                (k : ℂ) * (z * ∫ t in (k : ℝ)..((k : ℝ) + 1), (t : ℂ) ^ (-(z + 1))) := by
              ring
            rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, mul_add, ih hk1,
              hstep, hassoc, hpow_int]
            rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
                  ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
              sum_insert (by simp)]
            have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
            have hk1_ne : ((k : ℂ) + 1) ≠ 0 := by
              have : (0 : ℝ) < (k : ℝ) + 1 := by positivity
              exact_mod_cast this.ne'
            have hkp : (k : ℂ) ^ (1 - z) = (k : ℂ) * (k : ℂ) ^ (-z) := by
              rw [sub_eq_add_neg, Complex.cpow_add _ _ hk_ne, Complex.cpow_one]
            have hk1p :
                ((k + 1 : ℕ) : ℂ) ^ (1 - z) = ((k : ℂ) + 1) * ((k : ℂ) + 1) ^ (-z) := by
              push_cast
              rw [sub_eq_add_neg, Complex.cpow_add _ _ hk1_ne, Complex.cpow_one]
            rw [hkp, hk1p]
            push_cast
            ring
      rw [← intervalIntegral.integral_of_le (by exact_mod_cast hN : (1 : ℝ) ≤ N)]
      exact hrec N hN

    have htail : z * ∫ t in Set.Ioi (N : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)) =
        z * ((N : ℂ) ^ (1 - z) / (z - 1)) -
        z * ∫ t in Set.Ioi (N : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
      have ht_int : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (-z)) (Set.Ioi (N : ℝ)) := by
        refine (integrableOn_Ioi_rpow_of_lt (by linarith : -z.re < -1) hNpos).mono'
          (aestronglyMeasurable_ofReal_cpow_Ioi hN (-z)) ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Complex.norm_cpow_eq_rpow_re_of_pos (hNpos.trans ht)]; simp
      have hsub_eq : Set.EqOn (fun t : ℝ ↦ (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(z + 1)))
          (fun t : ℝ ↦
            (t : ℂ) ^ (-z) - ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1)))
          (Set.Ioi (N : ℝ)) := by
        intro t ht
        dsimp only
        have ht_pos : 0 < t := hNpos.trans ht
        have ht_ne : (t : ℂ) ≠ 0 := by exact_mod_cast ht_pos.ne'
        have hpow : (t : ℂ) ^ (-z) = (t : ℂ) * (t : ℂ) ^ (-(z + 1)) := by
          rw [show (-z : ℂ) = 1 + -(z + 1) by ring, Complex.cpow_add _ _ ht_ne, Complex.cpow_one]
        rw [hpow, Complex.ofReal_sub, Complex.ofReal_natCast]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hsub_eq,
        integral_sub ht_int (integrableOn_sawtooth_mul_cpow hN (zero_lt_one.trans hz)),
        integral_Ioi_cpow_eq hN hz, mul_sub]
    rw [hsplit, mul_add, hfin, htail] at hL1
    have hzeta1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp [hz1']
    rw [hzeta1, hL1]
    dsimp only [RHS]
    field_simp [hz1']
    ring
  have hident := hRHS_an.eqOn_of_preconnected_of_eventuallyEq hZ_an
    (convex_halfSpace_re_gt 0).isPreconnected
    (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re}) heq hs
  dsimp only [RHS] at hident
  rw [riemannZeta_eq_inv_sub_mul hs1, ← hident]
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  field_simp [hs1']

theorem norm_riemannZeta_sub_sum_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - ∑ n ∈ Icc 1 N, (n : ℂ) ^ (-s)‖ ≤
      (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ + ‖s‖ / s.re * (N : ℝ) ^ (-s.re) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [riemannZeta_eq_sum_add_div_sub_mul_integral hN hs hs1, add_sub_assoc, add_sub_cancel_left]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    simp only [sub_re, one_re]
    exact le_rfl
  · rw [norm_mul]
    set I_saw : ℂ :=
      ∫ t in Set.Ioi (N : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
    have hint_le : ‖I_saw‖ ≤ (N : ℝ) ^ (-s.re) / s.re := by
      have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(s.re + 1))) (Set.Ioi (N : ℝ)) :=
        integrableOn_Ioi_rpow_of_lt (by linarith) hNpos
      have hle : ‖I_saw‖ ≤ ∫ t in Set.Ioi (N : ℝ), t ^ (-(s.re + 1)) := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine setIntegral_mono_on (integrableOn_sawtooth_mul_cpow hN hs).norm hdom
          measurableSet_Ioi fun t ht ↦ ?_
        have ht_pos : 0 < t := hNpos.trans ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
          Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
        simp only [neg_re, add_re, one_re]
        exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _)
          (by linarith [Nat.lt_floor_add_one t])
      refine hle.trans_eq ?_
      rw [integral_Ioi_rpow_of_lt (by linarith) hNpos]
      have h1 : -(s.re + 1) + 1 = -s.re := by ring
      rw [h1]
      ring
    calc ‖s‖ * ‖I_saw‖ ≤ ‖s‖ * ((N : ℝ) ^ (-s.re) / s.re) :=
          mul_le_mul_of_nonneg_left hint_le (norm_nonneg s)
      _ = ‖s‖ / s.re * (N : ℝ) ^ (-s.re) := by ring

theorem norm_riemannZeta_le_of_half_le_re {s : ℂ} (hre : (1 / 2 : ℝ) ≤ s.re)
    (him : 1 ≤ |s.im|) :
    ‖riemannZeta s‖ ≤ 4 * (1 + |s.im|) + 2 * s.re := by
  have hs_pos : 0 < s.re := by linarith
  have ht_ne : s.im ≠ 0 := by intro h; rw [h, abs_zero] at him; linarith
  have h := norm_riemannZeta_sub_sum_le (N := 1) le_rfl hs_pos (fun h ↦ ht_ne (by simp [h]))
  simp only [Nat.cast_one, Real.one_rpow, Finset.Icc_self, sum_singleton, Complex.one_cpow,
    mul_one] at h
  have hnorm_le : ‖riemannZeta s‖ ≤ 1 + (1 / |s.im| + ‖s‖ / s.re) := by
    have himle : |s.im| ≤ ‖s - 1‖ := by simpa using Complex.abs_im_le_norm (s - 1)
    have hdiv := one_div_le_one_div_of_le (abs_pos.mpr ht_ne) himle
    have htri2 := norm_le_norm_sub_add (riemannZeta s) (1 : ℂ)
    rw [norm_one] at htri2
    linarith
  have hs_le : ‖s‖ ≤ s.re + |s.im| := by
    calc ‖s‖ ≤ |s.re| + |s.im| := Complex.norm_le_abs_re_add_abs_im s
      _ = s.re + |s.im| := by rw [abs_of_pos hs_pos]
  have hdiv1 : 1 / |s.im| ≤ 1 := by
    rw [div_le_one (by linarith)]; exact him
  have hdiv2 : ‖s‖ / s.re ≤ 2 * (s.re + |s.im|) := by
    calc ‖s‖ / s.re ≤ (s.re + |s.im|) / s.re := div_le_div_of_nonneg_right hs_le hs_pos.le
      _ ≤ (s.re + |s.im|) / (1 / 2) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hre
      _ = 2 * (s.re + |s.im|) := by ring
  linarith

end RiemannZeta
end FourthMoment
/-
# Fourth moment bound for the Riemann zeta function on the critical line

Proves OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R1_H1_R1.H1:
there exists C > 0 such that for all T >= 2,
integral_0^T |zeta(1/2 + it)|^4 dt <= C * T * (log T)^4.

Reuses the fourth-moment proof (Euler-Maclaurin, Stirling/chi bounds, approximate functional
equation for zeta^2, and mean value estimate) from merged R1.H1 (@jarrettbranch, @Oceanswave):
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/DensityHypothesis.guth_maynard_zero_density.R1.H1.lean
-/

-- Step DensityHypothesis.guth_maynard_zero_density.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction DensityHypothesis.guth_maynard_zero_density.R1.H2.R1.H1.R1
-- Credit: @ordinarybob

namespace Ingham
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ ^ 4 ≤ C * T * Real.log T ^ 4
end Ingham

section FourthMoment
open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

namespace FourthMomentRZ

private lemma im_mul_arg_sub_pi_div_two_abs_le {s : ℂ} (hre : 0 < s.re) :
    |s.im * s.arg - (π / 2) * (|s.im|)| ≤ s.re := by
  rcases eq_or_ne s.im 0 with him0 | him_ne
  · simp [him0, hre.le]
  · have hpos : 0 < |s.im| := abs_pos.mpr him_ne
    have hs_ne : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hre; exact lt_irrefl 0 hre
    have hnorm_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs_ne
    have harg_nonneg : ∀ z : ℂ, 0 < z.im → 0 ≤ z.arg := fun z hz ↦
      Complex.arg_nonneg_iff.mpr hz.le
    have hsign : s.im * s.arg = |s.im| * |s.arg| := by
      rcases lt_or_gt_of_ne him_ne with hneg | hpos'
      · have harg_neg : s.arg < 0 := Complex.arg_neg_iff.mpr hneg
        rw [abs_of_neg hneg, abs_of_neg harg_neg]; ring
      · have harg_nn : 0 ≤ s.arg := harg_nonneg s hpos'
        rw [abs_of_pos hpos', abs_of_nonneg harg_nn]
    have habs_arg_le : |s.arg| ≤ π / 2 := by
      rw [Complex.arg_of_re_nonneg hre.le]
      exact abs_le.mpr ⟨Real.neg_pi_div_two_le_arcsin _, Real.arcsin_le_pi_div_two _⟩
    have hsin_abs : Real.sin |s.arg| = |s.im| / ‖s‖ := by
      rcases lt_or_gt_of_ne him_ne with hneg | hpos'
      · have harg_neg : s.arg < 0 := Complex.arg_neg_iff.mpr hneg
        rw [abs_of_neg harg_neg, Real.sin_neg, Complex.sin_arg, abs_of_neg hneg, neg_div]
      · have harg_nn : 0 ≤ s.arg := harg_nonneg s hpos'
        rw [abs_of_nonneg harg_nn, Complex.sin_arg, abs_of_pos hpos']
    have hcos_abs : Real.cos |s.arg| = s.re / ‖s‖ := by
      rw [Real.cos_abs, Complex.cos_arg hs_ne]
    set θ : ℝ := π / 2 - |s.arg|
    have hθ_nonneg : 0 ≤ θ := by dsimp only [θ]; linarith
    have hθ_lt : θ < π / 2 := by
      have harg_pos : 0 < |s.arg| := by
        by_contra h0
        have hzero : |s.arg| = 0 := le_antisymm (not_lt.mp h0) (abs_nonneg _)
        rw [hzero, Real.sin_zero] at hsin_abs
        exact (div_pos hpos hnorm_pos).ne' hsin_abs.symm
      dsimp only [θ]; linarith
    have htan_θ : Real.tan θ = s.re / |s.im| := by
      rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
        hcos_abs, hsin_abs, div_div_div_cancel_right₀ hnorm_pos.ne']
    have hθ_eq : θ = Real.arctan (s.re / |s.im|) := by
      rw [← htan_θ, Real.arctan_tan (by linarith [Real.pi_pos]) hθ_lt]
    rw [hsign, show |s.im| * |s.arg| - π / 2 * |s.im| = -(|s.im| * θ) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg hpos.le hθ_nonneg), hθ_eq]
    have harctan : Real.arctan (s.re / |s.im|) ≤ s.re / |s.im| := by
      have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (s.re / |s.im|),
          HasDerivAt (fun u : ℝ ↦ u - Real.arctan u) (1 - 1 / (1 + x ^ 2)) x := fun x _ ↦
        (hasDerivAt_id x).sub (Real.hasDerivAt_arctan x)
      have hmono : MonotoneOn (fun u : ℝ ↦ u - Real.arctan u) (Set.Icc 0 (s.re / |s.im|)) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc _ _)
          (fun x _ ↦ (continuousAt_id.sub Real.continuous_arctan.continuousAt).continuousWithinAt)
          (fun x hx ↦ (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt)
          fun x hx ↦ ?_
        rw [(hderiv x (interior_subset hx)).deriv, one_div]
        have : (1 + x ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
        linarith
      have h0 := hmono (Set.left_mem_Icc.mpr (div_pos hre hpos).le)
        (Set.right_mem_Icc.mpr (div_pos hre hpos).le) (div_pos hre hpos).le
      simp only [Real.arctan_zero, sub_zero] at h0
      linarith
    calc |s.im| * Real.arctan (s.re / |s.im|) ≤ |s.im| * (s.re / |s.im|) :=
            mul_le_mul_of_nonneg_left harctan hpos.le
      _ = s.re := mul_div_cancel₀ s.re hpos.ne'

private lemma norm_Gamma_re_half_le {s : ℂ} (hs : s.re = 1 / 2) :
    ‖Complex.Gamma s‖ ≤ √(2 * π) * rexp (-π * |s.im| / 2) := by
  have hconj : 1 - s = starRingEnd ℂ s := by
    apply Complex.ext
    · simp [hs]; norm_num
    · simp
  have hrefl : Complex.Gamma s * starRingEnd ℂ (Complex.Gamma s) =
      (π : ℂ) / Complex.sin ((π : ℂ) * s) := by
    rw [← Complex.Gamma_conj, ← hconj, Complex.Gamma_mul_Gamma_one_sub]
  have hsin_eq : Complex.sin ((π : ℂ) * s) = (Real.cosh (π * s.im) : ℂ) := by
    have hs_eq : (π : ℂ) * s = (π : ℂ) / 2 + ((π * s.im : ℝ) : ℂ) * I := by
      apply Complex.ext
      · simp [hs]; ring
      · simp
    rw [hs_eq, add_comm, Complex.sin_add_pi_div_two, Complex.cos_mul_I, Complex.ofReal_cosh]
  have hcosh_pos : 0 < Real.cosh (π * s.im) := Real.cosh_pos _
  have hcosh_ge : rexp (π * |s.im|) / 2 ≤ Real.cosh (π * s.im) := by
    rw [Real.cosh_eq]
    rcases le_or_gt 0 s.im with h | h
    · rw [abs_of_nonneg h]; linarith [Real.exp_pos (-(π * s.im))]
    · rw [abs_of_neg h, mul_neg]; linarith [Real.exp_pos (π * s.im)]
  have hsq : ‖Complex.Gamma s‖ ^ 2 ≤ 2 * π * rexp (-π * |s.im|) := by
    have hn : ‖Complex.Gamma s‖ ^ 2 = ‖Complex.Gamma s * starRingEnd ℂ (Complex.Gamma s)‖ := by
      rw [norm_mul, Complex.norm_conj, sq]
    rw [hn, hrefl, hsin_eq, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Real.norm_of_nonneg hcosh_pos.le]
    calc π / Real.cosh (π * s.im) ≤ π / (rexp (π * |s.im|) / 2) :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hcosh_ge
      _ = 2 * π * rexp (-π * |s.im|) := by
          rw [show -π * |s.im| = -(π * |s.im|) by ring, Real.exp_neg, div_div_eq_mul_div,
            div_eq_mul_inv]
          ring
  have hrhs : (√(2 * π) * rexp (-π * |s.im| / 2)) ^ 2 = 2 * π * rexp (-π * |s.im|) := by
    rw [mul_pow, Real.sq_sqrt (by positivity), sq, ← Real.exp_add]
    congr 2; ring
  have hnn : 0 ≤ √(2 * π) * rexp (-π * |s.im| / 2) := by positivity
  nlinarith [norm_nonneg (Complex.Gamma s)]

private lemma norm_Gamma_re_three_halves_le {s : ℂ} (hs : s.re = 3 / 2) :
    ‖Complex.Gamma s‖ ≤ √(2 * π) * (1 + |s.im|) * rexp (-π * |s.im| / 2) := by
  have hsm1_re : (s - 1).re = 1 / 2 := by simp [hs]; norm_num
  have hsm1_ne : s - 1 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; rw [hsm1_re, zero_re] at this; norm_num at this
  have hrec : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
    simpa using Complex.Gamma_add_one (s - 1) hsm1_ne
  have hnorm_sm1 : ‖s - 1‖ ≤ 1 + |s.im| := by
    have h1 : ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im _
    rw [hsm1_re, abs_of_nonneg (by norm_num)] at h1
    simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
    linarith
  have hhalf := norm_Gamma_re_half_le hsm1_re
  simp only [Complex.sub_im, Complex.one_im, sub_zero] at hhalf
  rw [hrec, norm_mul]
  calc ‖s - 1‖ * ‖Complex.Gamma (s - 1)‖
      ≤ (1 + |s.im|) * (√(2 * π) * rexp (-π * |s.im| / 2)) := by gcongr
    _ = √(2 * π) * (1 + |s.im|) * rexp (-π * |s.im| / 2) := by ring

private lemma norm_Gamma_le_real_Gamma {s : ℂ} (hs : 0 < s.re) :
    ‖Complex.Gamma s‖ ≤ Real.Gamma s.re := by
  rw [Complex.Gamma_eq_integral hs, Real.Gamma_eq_integral hs]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  have hx_pos : 0 < x := hx
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
  simp

private lemma exists_norm_Gamma_le_on_base_strip :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 →
      ‖Complex.Gamma s‖ ≤ C * (1 + |s.im|) ^ (s.re - 1 / 2) * rexp (-π * |s.im| / 2) := by
  set f : ℂ → ℂ := fun s ↦
    Complex.Gamma s * cexp (-(s - 1 / 2) * Complex.log (s + 1))
  have hlog_re : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 3 / 2 →
      (-(s.re - 1 / 2) * Real.log (1 + |s.im|) + π * |s.im| / 2 - 5 ≤
        (-(s - 1 / 2) * Complex.log (s + 1)).re ∧
      (-(s - 1 / 2) * Complex.log (s + 1)).re ≤
        -(s.re - 1 / 2) * Real.log (1 + |s.im|) + π * |s.im| / 2 + 5) := by
    intro s hs_lo hs_hi
    set w : ℂ := s + 1
    have hw_re : w.re = s.re + 1 := by simp [w]
    have hw_im : w.im = s.im := by simp [w]
    have hw_re_pos : 0 < w.re := by linarith
    have hre_calc : (-(s - 1 / 2) * Complex.log w).re =
        -(s.re - 1 / 2) * Real.log ‖w‖ + s.im * w.arg := by
      simp only [Complex.mul_re, Complex.neg_re, Complex.sub_re, Complex.div_ofNat_re,
        Complex.one_re, Complex.neg_im, Complex.sub_im, Complex.div_ofNat_im, Complex.one_im,
        Complex.log_re, Complex.log_im]
      ring
    rw [hre_calc]
    have harg := im_mul_arg_sub_pi_div_two_abs_le hw_re_pos
    rw [hw_im, hw_re] at harg
    have harg_b := abs_le.mp harg
    have hnorm_lo : (1 + |s.im|) / 2 ≤ ‖w‖ := by
      have h1 : (1 : ℝ) ≤ ‖w‖ := by
        calc (1 : ℝ) ≤ w.re := by linarith
          _ ≤ |w.re| := le_abs_self _
          _ ≤ ‖w‖ := Complex.abs_re_le_norm w
      have h2 : |s.im| ≤ ‖w‖ := by rw [← hw_im]; exact Complex.abs_im_le_norm w
      linarith
    have hnorm_pos : 0 < ‖w‖ := by linarith [abs_nonneg s.im]
    have hnorm_hi : ‖w‖ ≤ 3 * (1 + |s.im|) := by
      have h1 : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
      rw [abs_of_pos hw_re_pos, hw_re, hw_im] at h1
      linarith [abs_nonneg s.im]
    have hlog_lo : Real.log (1 + |s.im|) - Real.log 2 ≤ Real.log ‖w‖ := by
      have h := Real.log_le_log (by positivity) hnorm_lo
      rwa [Real.log_div (by positivity) two_ne_zero] at h
    have hlog_hi : Real.log ‖w‖ ≤ Real.log (1 + |s.im|) + Real.log 3 := by
      have h := Real.log_le_log hnorm_pos hnorm_hi
      rw [Real.log_mul (by norm_num) (by positivity)] at h
      linarith
    have hlog2 : Real.log 2 ≤ 2 := by
      have : (2 : ℝ) ≤ rexp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log zero_lt_two this
    have hlog3 : Real.log 3 ≤ 2 := by
      have : (3 : ℝ) ≤ rexp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      simpa [Real.log_exp] using Real.log_le_log (by norm_num) this
    have hc_nn : 0 ≤ s.re - 1 / 2 := by linarith
    have hc_le : s.re - 1 / 2 ≤ 1 := by linarith
    constructor <;> nlinarith [Real.log_pos one_lt_two, Real.log_pos (by norm_num : (1 : ℝ) < 3)]
  have hf_diff : DiffContOnCl ℂ f (Complex.re ⁻¹' Set.Ioo (1 / 2) (3 / 2)) := by
    have hdiff_strip : DifferentiableOn ℂ f (Complex.re ⁻¹' Set.Icc (1 / 2) (3 / 2)) := by
      intro s hs
      have hs_re : (1 / 2 : ℝ) ≤ s.re := hs.1
      have hG : DifferentiableAt ℂ Complex.Gamma s :=
        Complex.differentiableAt_Gamma s fun m hm ↦ by
          have := congrArg Complex.re hm
          simp only [Complex.neg_re, Complex.natCast_re] at this
          linarith [Nat.cast_nonneg (α := ℝ) m]
      have hsp : s + 1 ∈ Complex.slitPlane := Or.inl (by simp; linarith)
      have hL : DifferentiableAt ℂ (fun z ↦ Complex.log (z + 1)) s :=
        (Complex.hasDerivAt_log hsp).differentiableAt.comp s (differentiableAt_id.add_const 1)
      have hE : DifferentiableAt ℂ (fun z ↦ cexp (-(z - 1 / 2) * Complex.log (z + 1))) s :=
        ((differentiableAt_id.sub_const (1 / 2 : ℂ)).neg.mul hL).cexp
      exact (hG.mul hE).differentiableWithinAt
    have hcl : closure (Complex.re ⁻¹' Set.Ioo (1 / 2) (3 / 2)) ⊆
        Complex.re ⁻¹' Set.Icc (1 / 2) (3 / 2) :=
      closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_re)
    exact ⟨hdiff_strip.mono (Set.preimage_mono Set.Ioo_subset_Icc_self),
      hdiff_strip.continuousOn.mono hcl⟩
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (1 / 2 : ℝ)) (b := 3 / 2)).exists_bound_of_continuousOn
    (f := Real.Gamma) fun x hx ↦
      (Real.differentiableAt_Gamma fun m hm ↦ by
        linarith [hx.1, Nat.cast_nonneg (α := ℝ) m]).continuousAt.continuousWithinAt
  have hB : ∃ c < π / (3 / 2 - 1 / 2), ∃ B,
      f =O[comap (_root_.abs ∘ Complex.im) atTop ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo (1 / 2) (3 / 2))]
        fun z ↦ rexp (B * rexp (c * |z.im|)) := by
    refine ⟨1, by rw [show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, div_one]; linarith [Real.two_le_pi],
      π / 2, Asymptotics.IsBigO.of_bound (max M₀ 0 * rexp 5) ?_⟩
    rw [Filter.eventually_inf_principal]
    filter_upwards with z hz
    have hz_lo : (1 / 2 : ℝ) ≤ z.re := hz.1.le
    have hz_hi : z.re ≤ 3 / 2 := hz.2.le
    have hG : ‖Complex.Gamma z‖ ≤ max M₀ 0 := by
      have h1 := norm_Gamma_le_real_Gamma (by linarith : 0 < z.re)
      have h2 := hM₀ z.re ⟨hz_lo, hz_hi⟩
      rw [Real.norm_of_nonneg (Real.Gamma_pos_of_pos (by linarith)).le] at h2
      exact h1.trans (h2.trans (le_max_left _ _))
    have hE : ‖cexp (-(z - 1 / 2) * Complex.log (z + 1))‖ ≤
        rexp 5 * rexp (π / 2 * rexp (1 * |z.im|)) := by
      rw [Complex.norm_exp, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hre_hi := (hlog_re z hz_lo hz_hi).2
      have hlog_nn : 0 ≤ Real.log (1 + |z.im|) := Real.log_nonneg (by linarith [abs_nonneg z.im])
      have hexp_ge : |z.im| ≤ rexp (1 * |z.im|) := by
        rw [one_mul]; linarith [Real.add_one_le_exp |z.im|]
      have hterm_nn : 0 ≤ (z.re - 1 / 2) * Real.log (1 + |z.im|) :=
        mul_nonneg (by linarith) hlog_nn
      nlinarith [Real.pi_pos]
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp only [f]
    rw [norm_mul]
    calc ‖Complex.Gamma z‖ * ‖cexp (-(z - 1 / 2) * Complex.log (z + 1))‖
        ≤ max M₀ 0 * (rexp 5 * rexp (π / 2 * rexp (1 * |z.im|))) := by gcongr
      _ = max M₀ 0 * rexp 5 * rexp (π / 2 * rexp (1 * |z.im|)) := by ring
  set C₀ : ℝ := √(2 * π) * rexp 5
  have hleft : ∀ z : ℂ, z.re = 1 / 2 → ‖f z‖ ≤ C₀ := by
    intro z hz
    have hG := norm_Gamma_re_half_le hz
    have hre_hi := (hlog_re z (by linarith) (by linarith)).2
    rw [hz, sub_self, neg_zero, zero_mul, zero_add] at hre_hi
    dsimp only [f]
    rw [norm_mul, Complex.norm_exp]
    calc ‖Complex.Gamma z‖ * rexp (-(z - 1 / 2) * Complex.log (z + 1)).re
        ≤ (√(2 * π) * rexp (-π * |z.im| / 2)) * rexp (π * |z.im| / 2 + 5) := by
          gcongr
      _ = C₀ * (rexp (-π * |z.im| / 2) * rexp (π * |z.im| / 2)) := by
          dsimp only [C₀]; rw [Real.exp_add]; ring
      _ = C₀ := by
          rw [← Real.exp_add, show -π * |z.im| / 2 + π * |z.im| / 2 = 0 by ring,
            Real.exp_zero, mul_one]
  have hright : ∀ z : ℂ, z.re = 3 / 2 → ‖f z‖ ≤ C₀ := by
    intro z hz
    have hG := norm_Gamma_re_three_halves_le hz
    have hre_hi := (hlog_re z (by linarith) (by linarith)).2
    rw [hz, show (3 / 2 : ℝ) - 1 / 2 = 1 by norm_num, neg_one_mul] at hre_hi
    dsimp only [f]
    rw [norm_mul, Complex.norm_exp]
    have hpow : rexp (-Real.log (1 + |z.im|) + π * |z.im| / 2 + 5) =
        (1 + |z.im|)⁻¹ * rexp (π * |z.im| / 2) * rexp 5 := by
      rw [Real.exp_add, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity)]
    calc ‖Complex.Gamma z‖ * rexp (-(z - 1 / 2) * Complex.log (z + 1)).re
        ≤ (√(2 * π) * (1 + |z.im|) * rexp (-π * |z.im| / 2)) *
            rexp (-Real.log (1 + |z.im|) + π * |z.im| / 2 + 5) := by gcongr
      _ = C₀ * ((1 + |z.im|) * (1 + |z.im|)⁻¹) *
            (rexp (-π * |z.im| / 2) * rexp (π * |z.im| / 2)) := by
          dsimp only [C₀]; rw [hpow]; ring
      _ = C₀ := by
          rw [mul_inv_cancel₀ (by positivity), ← Real.exp_add,
            show -π * |z.im| / 2 + π * |z.im| / 2 = 0 by ring, Real.exp_zero, mul_one, mul_one]
  refine ⟨C₀ * rexp 5, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  have hmid := PhragmenLindelof.vertical_strip hf_diff hB hleft hright hs_lo hs_hi
  have hrecover : Complex.Gamma s = f s * cexp ((s - 1 / 2) * Complex.log (s + 1)) := by
    dsimp only [f]
    rw [mul_assoc, ← Complex.exp_add, show -(s - 1 / 2) * Complex.log (s + 1) +
      (s - 1 / 2) * Complex.log (s + 1) = 0 by ring, Complex.exp_zero, mul_one]
  have hre_lo := (hlog_re s hs_lo hs_hi).1
  have hre_pos : ((s - 1 / 2) * Complex.log (s + 1)).re ≤
      (s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5 := by
    have : ((s - 1 / 2) * Complex.log (s + 1)).re = -(-(s - 1 / 2) * Complex.log (s + 1)).re := by
      rw [← Complex.neg_re, neg_mul, neg_neg]
    linarith
  rw [hrecover, norm_mul, Complex.norm_exp]
  have hpow : rexp ((s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5) =
      rexp 5 * (1 + |s.im|) ^ (s.re - 1 / 2) * rexp (-π * |s.im| / 2) := by
    rw [show (s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5 =
      5 + (s.re - 1 / 2) * Real.log (1 + |s.im|) + (-π * |s.im| / 2) by ring,
      Real.exp_add, Real.exp_add, mul_comm (s.re - 1 / 2),
      ← Real.rpow_def_of_pos (by positivity)]
  calc ‖f s‖ * rexp ((s - 1 / 2) * Complex.log (s + 1)).re
      ≤ C₀ * rexp ((s.re - 1 / 2) * Real.log (1 + |s.im|) - π * |s.im| / 2 + 5) := by
        gcongr
    _ = C₀ * rexp 5 * (1 + |s.im|) ^ (s.re - 1 / 2) * rexp (-π * |s.im| / 2) := by
        rw [hpow]; ring

theorem exists_norm_Gamma_le_on_strip {B : ℝ} (_hB : (1 / 4 : ℝ) ≤ B) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∀ s : ℂ, (1 / 4 : ℝ) ≤ s.re → s.re ≤ B →
      ‖Complex.Gamma s‖ ≤ c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) * rexp (-π * |s.im| / 2) := by
  have hright_ind : ∀ n : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re →
      s.re ≤ 3 / 2 + (n : ℝ) →
      ‖Complex.Gamma s‖ ≤ C * (1 + |s.im|) ^ (s.re - 1 / 2) * rexp (-π * |s.im| / 2) := by
    intro n
    induction n with
    | zero =>
      simpa using exists_norm_Gamma_le_on_base_strip
    | succ k ih =>
      obtain ⟨C, hC, hbd⟩ := ih
      refine ⟨max C (C * (3 / 2 + (k : ℝ))), by positivity, fun s hs_lo hs_hi ↦ ?_⟩
      by_cases hle : s.re ≤ 3 / 2 + (k : ℝ)
      · exact (hbd s hs_lo hle).trans (by gcongr; exact le_max_left _ _)
      · push Not at hle
        have hkr : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hsm1_lo : (1 / 2 : ℝ) ≤ (s - 1).re := by simp; linarith
        have hsm1_hi : (s - 1).re ≤ 3 / 2 + (k : ℝ) := by simp; push_cast at hs_hi; linarith
        have hsm1_ne : s - 1 ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith
        have hrec : Complex.Gamma s = (s - 1) * Complex.Gamma (s - 1) := by
          have := Complex.Gamma_add_one (s - 1) hsm1_ne
          simpa using this
        have hnorm_sm1 : ‖s - 1‖ ≤ (3 / 2 + (k : ℝ)) * (1 + |s.im|) := by
          have h1 : ‖s - 1‖ ≤ |(s - 1).re| + |(s - 1).im| := Complex.norm_le_abs_re_add_abs_im _
          rw [abs_of_pos (by linarith : 0 < (s - 1).re)] at h1
          simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im,
            sub_zero] at h1 hsm1_hi
          nlinarith [abs_nonneg s.im]
        have hprev := hbd (s - 1) hsm1_lo hsm1_hi
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at hprev
        rw [hrec, norm_mul]
        calc ‖s - 1‖ * ‖Complex.Gamma (s - 1)‖
            ≤ ((3 / 2 + (k : ℝ)) * (1 + |s.im|)) *
                (C * (1 + |s.im|) ^ (s.re - 1 - 1 / 2) * rexp (-π * |s.im| / 2)) := by gcongr
          _ = C * (3 / 2 + (k : ℝ)) * ((1 + |s.im|) ^ (s.re - 1 - 1 / 2) * (1 + |s.im|)) *
                rexp (-π * |s.im| / 2) := by ring
          _ = C * (3 / 2 + (k : ℝ)) * (1 + |s.im|) ^ (s.re - 1 / 2) *
                rexp (-π * |s.im| / 2) := by
              rw [show s.re - 1 / 2 = (s.re - 1 - 1 / 2) + 1 by ring,
                Real.rpow_add (by positivity), Real.rpow_one]
          _ ≤ max C (C * (3 / 2 + (k : ℝ))) * (1 + |s.im|) ^ (s.re - 1 / 2) *
                rexp (-π * |s.im| / 2) := by gcongr; exact le_max_right _ _
  set N : ℕ := ⌈B⌉₊
  obtain ⟨C, hC, hbd⟩ := hright_ind N
  refine ⟨8 * C, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  by_cases hhalf : (1 / 2 : ℝ) ≤ s.re
  · have hleN : s.re ≤ 3 / 2 + (N : ℝ) := by
      have h1 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
      linarith
    exact (hbd s hhalf hleN).trans (by gcongr; linarith)
  · push Not at hhalf
    have hs_ne : s ≠ 0 := fun h ↦ by rw [h, zero_re] at hs_lo; linarith
    have hs1_lo : (1 / 2 : ℝ) ≤ (s + 1).re := by simp; linarith
    have hs1_hi : (s + 1).re ≤ 3 / 2 + (N : ℝ) := by
      have hN : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      simp; linarith
    have hprev := hbd (s + 1) hs1_lo hs1_hi
    simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, add_zero] at hprev
    have hnorm_s : (1 / 8 : ℝ) * (1 + |s.im|) ≤ ‖s‖ := by
      have h1 : (1 / 4 : ℝ) ≤ ‖s‖ :=
        hs_lo.trans ((le_abs_self s.re).trans (Complex.abs_re_le_norm s))
      have h2 : |s.im| ≤ ‖s‖ := Complex.abs_im_le_norm s
      linarith
    have hrec : ‖Complex.Gamma s‖ = ‖Complex.Gamma (s + 1)‖ / ‖s‖ := by
      rw [Complex.Gamma_add_one s hs_ne, norm_mul, mul_div_cancel_left₀ _ (norm_ne_zero_iff.mpr hs_ne)]
    rw [hrec]
    calc ‖Complex.Gamma (s + 1)‖ / ‖s‖
        ≤ (C * (1 + |s.im|) ^ (s.re + 1 - 1 / 2) * rexp (-π * |s.im| / 2)) /
            ((1 / 8 : ℝ) * (1 + |s.im|)) :=
          div_le_div₀ (by positivity) hprev (by positivity) hnorm_s
      _ = 8 * C * ((1 + |s.im|) ^ (s.re + 1 - 1 / 2) / (1 + |s.im|)) *
            rexp (-π * |s.im| / 2) := by
          rw [div_mul_eq_div_div_swap, show (1 / 8 : ℝ) = (8 : ℝ)⁻¹ by norm_num, div_inv_eq_mul]
          ring
      _ = 8 * C * (1 + |s.im|) ^ (s.re - 1 / 2) * rexp (-π * |s.im| / 2) := by
          rw [show s.re + 1 - 1 / 2 = (s.re - 1 / 2) + 1 by ring,
            Real.rpow_add (by positivity), Real.rpow_one, mul_div_cancel_right₀ _ (by positivity)]

theorem exists_norm_chi_factor_le {B : ℝ} (hB : (1 / 2 : ℝ) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ B →
      ‖(2 : ℂ) * (2 * (π : ℂ)) ^ (-s) * Complex.Gamma s * Complex.cos (π * s / 2)‖ ≤
        C * (1 + |s.im|) ^ (s.re - 1 / 2) := by
  obtain ⟨c₂, hc₂, hst⟩ := exists_norm_Gamma_le_on_strip (B := B) (by linarith)
  refine ⟨2 * c₂, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  have hGamma := hst s (by linarith) hs_hi
  have h2pi : ‖(2 * (π : ℂ)) ^ (-s)‖ ≤ 1 := by
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
  have hcos : ‖Complex.cos (π * s / 2)‖ ≤ rexp (π * |s.im| / 2) := by
    rw [Complex.cos]
    have him1 : (π * s / 2 * I).re = -(π * s.im / 2) := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    have him2 : (-(π * s / 2) * I).re = π * s.im / 2 := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    calc ‖(cexp (π * s / 2 * I) + cexp (-(π * s / 2) * I)) / 2‖
        = ‖cexp (π * s / 2 * I) + cexp (-(π * s / 2) * I)‖ / 2 := by
            rw [norm_div, Complex.norm_ofNat]
      _ ≤ (‖cexp (π * s / 2 * I)‖ + ‖cexp (-(π * s / 2) * I)‖) / 2 := by
            gcongr; exact norm_add_le _ _
      _ = (rexp (-(π * s.im / 2)) + rexp (π * s.im / 2)) / 2 := by
            rw [Complex.norm_exp, Complex.norm_exp, him1, him2]
      _ ≤ (rexp (π * |s.im| / 2) + rexp (π * |s.im| / 2)) / 2 := by
            gcongr
            · have : -s.im ≤ |s.im| := neg_le_abs s.im
              nlinarith [Real.pi_pos]
            · have : s.im ≤ |s.im| := le_abs_self s.im
              nlinarith [Real.pi_pos]
      _ = rexp (π * |s.im| / 2) := by ring
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖(2 * (π : ℂ)) ^ (-s)‖ * ‖Complex.Gamma s‖ * ‖Complex.cos (π * s / 2)‖
      ≤ 2 * 1 * (c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) * rexp (-π * |s.im| / 2)) *
          rexp (π * |s.im| / 2) := by gcongr
    _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) *
          (rexp (-π * |s.im| / 2) * rexp (π * |s.im| / 2)) := by ring
    _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) := by
          rw [← Real.exp_add, show -π * |s.im| / 2 + π * |s.im| / 2 = 0 by ring, Real.exp_zero,
            mul_one]

theorem exists_norm_riemannZeta_le_on_strip (a b : ℝ) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ C * (1 + |s.im|) ^ A := by
  set B : ℝ := max (1 / 2) (max b (1 - a))
  obtain ⟨Cχ, hCχ, hχ⟩ := exists_norm_chi_factor_le (B := B) (le_max_left _ _)
  set C₀ : ℝ := max (4 + 2 * B) (Cχ * (4 + 2 * B))
  set A₀ : ℝ := max 1 (B + 1 / 2)
  refine ⟨C₀, A₀, by positivity, by positivity, fun s hsa hsb him ↦ ?_⟩
  rcases le_or_gt (1 / 2 : ℝ) s.re with hge | hlt
  · have h1 := RiemannZeta.norm_riemannZeta_le_of_half_le_re hge him
    have hsb' : s.re ≤ B := hsb.trans ((le_max_left _ _).trans (le_max_right _ _))
    have hbase : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    calc ‖riemannZeta s‖ ≤ 4 * (1 + |s.im|) + 2 * B * (1 + |s.im|) := by
            nlinarith [abs_nonneg s.im]
      _ = (4 + 2 * B) * (1 + |s.im|) ^ (1 : ℝ) := by rw [Real.rpow_one]; ring
      _ ≤ C₀ * (1 + |s.im|) ^ A₀ := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_left _ _
  ·
    set w : ℂ := 1 - s
    have hw_re_lo : (1 / 2 : ℝ) ≤ w.re := by simp [w]; linarith
    have hw_re_hi : w.re ≤ B := by
      simp only [w, sub_re, one_re]
      exact (by linarith : 1 - s.re ≤ 1 - a).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hw_im : |w.im| = |s.im| := by simp [w]
    have hw_not_neg : ∀ n : ℕ, w ≠ -n := fun n h ↦ by
      have := congrArg Complex.re h
      simp only [neg_re, natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne_one : w ≠ 1 := fun h ↦ by
      have := congrArg Complex.im h
      simp only [w, sub_im, one_im, zero_sub, neg_eq_zero] at this
      rw [this, abs_zero] at him; linarith
    have hfe := riemannZeta_one_sub hw_not_neg hw_ne_one
    rw [show 1 - w = s by simp [w]] at hfe
    rw [hfe, norm_mul]
    have hχ_bd := hχ w hw_re_lo hw_re_hi
    have hζ_bd := RiemannZeta.norm_riemannZeta_le_of_half_le_re hw_re_lo (by rwa [hw_im])
    rw [hw_im] at hχ_bd hζ_bd
    have hbase : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
    calc ‖(2 : ℂ) * (2 * (π : ℂ)) ^ (-w) * Complex.Gamma w * Complex.cos (π * w / 2)‖ *
          ‖riemannZeta w‖
        ≤ (Cχ * (1 + |s.im|) ^ (w.re - 1 / 2)) * ((4 + 2 * B) * (1 + |s.im|)) := by
          gcongr; nlinarith [abs_nonneg s.im]
      _ = (Cχ * (4 + 2 * B)) * (1 + |s.im|) ^ (w.re + 1 / 2) := by
          rw [show (1 + |s.im|) ^ (w.re + 1 / 2) =
            (1 + |s.im|) ^ (w.re - 1 / 2) * (1 + |s.im|) by
              rw [show w.re + 1 / 2 = (w.re - 1 / 2) + 1 by ring,
                Real.rpow_add (by positivity), Real.rpow_one]]
          ring
      _ ≤ C₀ * (1 + |s.im|) ^ A₀ := by
          gcongr
          · exact le_max_right _ _
          · exact (by linarith : w.re + 1 / 2 ≤ B + 1 / 2).trans (le_max_right _ _)

private lemma natCast_cpow_neg_mul_I {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(t : ℂ) * I) = cexp (I * (-(Real.log n) : ℝ) * (t : ℂ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hn_pos.le]
  congr 1; push_cast; ring

private lemma norm_natCast_cpow_neg_mul_I {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ‖(n : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
  rw [natCast_cpow_neg_mul_I hn,
    show I * (-(Real.log n) : ℝ) * (t : ℂ) = (((-(Real.log n) * t : ℝ) : ℂ) * I) by
      push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma gaussian_fourier_eval {T : ℝ} (hT : 0 < T) (ω : ℝ) :
    ∫ t : ℝ, cexp (I * (ω : ℂ) * (t : ℂ)) *
        cexp (-(((1 / (4 * T ^ 2) : ℝ) : ℂ)) * (t : ℂ) ^ 2) =
      ((2 * √π * T * rexp (-(T ^ 2 * ω ^ 2)) : ℝ) : ℂ) := by
  set b : ℝ := 1 / (4 * T ^ 2)
  have hb : 0 < b := by positivity
  have h := fourierIntegral_gaussian (b := (b : ℂ))
    (by simpa only [Complex.ofReal_re] using hb) (ω : ℂ)
  rw [h]
  have hpi_b : ((π : ℂ) / (b : ℂ)) ^ (1 / 2 : ℂ) = ((2 * √π * T : ℝ) : ℂ) := by
    have hdiv : (π : ℂ) / (b : ℂ) = (((4 * π * T ^ 2 : ℝ) : ℂ)) := by
      dsimp only [b]; push_cast; field_simp [hT.ne']
    rw [hdiv, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow]
    have hsq : 4 * π * T ^ 2 = (2 * √π * T) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le]; ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have hexp : cexp (-((ω : ℂ) ^ 2) / (4 * (b : ℂ))) =
      ((rexp (-(T ^ 2 * ω ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]
    congr 1
    dsimp only [b]
    push_cast
    field_simp [hT.ne']
  rw [hpi_b, hexp, ← Complex.ofReal_mul]

private lemma gaussian_sum_Icc_le {c : ℝ} (hc : 0 < c) (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, rexp (-c * (k : ℝ) ^ 2) ≤ √(π / c) / 2 := by
  have hsum_int :
      ∑ k ∈ Finset.Icc 1 N, ∫ u in ((k : ℝ) - 1)..(k : ℝ), rexp (-c * u ^ 2) =
        ∫ u in (0 : ℝ)..(N : ℝ), rexp (-c * u ^ 2) := by
    induction N with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, sum_insert (by simp), ih, add_comm]
      have hcont : Continuous (fun u : ℝ ↦ rexp (-c * u ^ 2)) := by fun_prop
      have hsub : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
      rw [hsub]
      exact intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)
  have hstep : ∀ k ∈ Finset.Icc 1 N,
      rexp (-c * (k : ℝ) ^ 2) ≤
        ∫ u in ((k : ℝ) - 1)..(k : ℝ), rexp (-c * u ^ 2) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hk).1
    have hle : (k : ℝ) - 1 ≤ (k : ℝ) := by linarith
    have hcont : Continuous (fun u : ℝ ↦ rexp (-c * u ^ 2)) := by fun_prop
    calc rexp (-c * (k : ℝ) ^ 2)
        = ∫ _ in ((k : ℝ) - 1)..(k : ℝ), rexp (-c * (k : ℝ) ^ 2) := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ u in ((k : ℝ) - 1)..(k : ℝ), rexp (-c * u ^ 2) := by
            refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
              (hcont.intervalIntegrable _ _) fun u hu ↦ Real.exp_le_exp.mpr ?_
            have huk : u ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith [hu.1]) hu.2 2
            nlinarith
  calc ∑ k ∈ Finset.Icc 1 N, rexp (-c * (k : ℝ) ^ 2)
      ≤ ∑ k ∈ Finset.Icc 1 N, ∫ u in ((k : ℝ) - 1)..(k : ℝ), rexp (-c * u ^ 2) :=
        sum_le_sum hstep
    _ = ∫ u in (0 : ℝ)..(N : ℝ), rexp (-c * u ^ 2) := hsum_int
    _ = ∫ u in Set.Ioc (0 : ℝ) (N : ℝ), rexp (-c * u ^ 2) :=
        intervalIntegral.integral_of_le (Nat.cast_nonneg N)
    _ ≤ ∫ u in Set.Ioi (0 : ℝ), rexp (-c * u ^ 2) :=
        setIntegral_mono_set (integrable_exp_neg_mul_sq hc).integrableOn
          (Eventually.of_forall fun u ↦ (Real.exp_pos _).le)
          (Eventually.of_forall fun _ hu ↦ hu.1)
    _ = √(π / c) / 2 := integral_gaussian_Ioi c

private lemma sum_exp_log_diff_sq_le {N : ℕ} (hN : 1 ≤ N) {T : ℝ} (hT : 0 < T)
    {m : ℕ} (hm : m ∈ Finset.Icc 1 N) :
    ∑ n ∈ Finset.Icc 1 N, rexp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) ≤
      1 + √π * (N : ℝ) / T := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  set c : ℝ := (T / (N : ℝ)) ^ 2
  have hc : 0 < c := by positivity
  have hlog_ge : ∀ n ∈ Finset.Icc 1 N,
      ((n : ℝ) - (m : ℝ)) ^ 2 / (N : ℝ) ^ 2 ≤ (Real.log n - Real.log m) ^ 2 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hn).1
    have hnN : (n : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2
    have hm1 : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr (Finset.mem_Icc.mp hm).1
    have hmN : (m : ℝ) ≤ N := Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2
    suffices h : |(n : ℝ) - (m : ℝ)| / (N : ℝ) ≤ |Real.log n - Real.log m| by
      have hsq := pow_le_pow_left₀ (div_nonneg (abs_nonneg _) hNpos.le) h 2
      simpa only [div_pow, sq_abs] using hsq
    rcases le_total (m : ℝ) (n : ℝ) with hmn | hnm
    · rw [abs_of_nonneg (sub_nonneg.mpr hmn),
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hmn)),
        ← Real.log_div (by linarith) (by linarith)]
      have h1 : 1 - (m : ℝ) / (n : ℝ) ≤ Real.log ((n : ℝ) / (m : ℝ)) := by
        simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos (by linarith) (by linarith))
      refine le_trans ?_ h1
      rw [show 1 - (m : ℝ) / (n : ℝ) = ((n : ℝ) - m) / n by
        field_simp [show (n : ℝ) ≠ 0 by linarith]]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hmn) (by linarith) hnN
    · rw [abs_sub_comm (n : ℝ) m, abs_sub_comm (Real.log n) (Real.log m),
        abs_of_nonneg (sub_nonneg.mpr hnm),
        abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hnm)),
        ← Real.log_div (by linarith) (by linarith)]
      have h1 : 1 - (n : ℝ) / (m : ℝ) ≤ Real.log ((m : ℝ) / (n : ℝ)) := by
        simpa [inv_div] using Real.one_sub_inv_le_log_of_pos (div_pos (by linarith) (by linarith))
      refine le_trans ?_ h1
      rw [show 1 - (n : ℝ) / (m : ℝ) = ((m : ℝ) - n) / m by
        field_simp [show (m : ℝ) ≠ 0 by linarith]]
      exact div_le_div_of_nonneg_left (sub_nonneg.mpr hnm) (by linarith) hmN
  have h1 : ∑ n ∈ Finset.Icc 1 N, rexp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) ≤
      ∑ n ∈ Finset.Icc 1 N, rexp (-c * ((n : ℝ) - m) ^ 2) := by
    refine sum_le_sum fun n hn ↦ Real.exp_le_exp.mpr ?_
    have hge := hlog_ge n hn
    dsimp only [c]
    rw [div_pow, neg_mul, show T ^ 2 / (N : ℝ) ^ 2 * ((n : ℝ) - m) ^ 2 =
      T ^ 2 * (((n : ℝ) - m) ^ 2 / (N : ℝ) ^ 2) by ring]
    nlinarith [sq_nonneg T]
  refine h1.trans ?_
  have hsplit : ∑ n ∈ Finset.Icc 1 N, rexp (-c * ((n : ℝ) - m) ^ 2) =
      1 + ∑ n ∈ (Finset.Icc 1 N).filter (· < m), rexp (-c * ((n : ℝ) - m) ^ 2) +
        ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), rexp (-c * ((n : ℝ) - m) ^ 2) := by
    have hdisj : Disjoint ((Finset.Icc 1 N).filter (· < m)) ((Finset.Icc 1 N).filter (m < ·)) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hunion : (Finset.Icc 1 N).erase m =
        (Finset.Icc 1 N).filter (· < m) ∪ (Finset.Icc 1 N).filter (m < ·) := by
      ext x; simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [← Finset.add_sum_erase _ _ hm, hunion, sum_union hdisj]
    simp [add_assoc]
  have hlt_le : ∑ n ∈ (Finset.Icc 1 N).filter (· < m), rexp (-c * ((n : ℝ) - m) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 N, rexp (-c * (k : ℝ) ^ 2) := by
    have himg : ∑ n ∈ (Finset.Icc 1 N).filter (· < m), rexp (-c * ((n : ℝ) - m) ^ 2) =
        ∑ k ∈ ((Finset.Icc 1 N).filter (· < m)).image (fun n ↦ m - n),
          rexp (-c * (k : ℝ) ^ 2) := by
      rw [sum_image]
      · refine sum_congr rfl fun n hn ↦ ?_
        have hlt := (Finset.mem_filter.mp hn).2
        rw [Nat.cast_sub hlt.le]; congr 1; ring
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at hab; omega
    rw [himg]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ (Real.exp_pos _).le)
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
    have hn1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hlt := (Finset.mem_filter.mp hn).2
    have hm1 := Finset.mem_Icc.mp hm
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hgt_le : ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), rexp (-c * ((n : ℝ) - m) ^ 2) ≤
      ∑ k ∈ Finset.Icc 1 N, rexp (-c * (k : ℝ) ^ 2) := by
    have himg : ∑ n ∈ (Finset.Icc 1 N).filter (m < ·), rexp (-c * ((n : ℝ) - m) ^ 2) =
        ∑ k ∈ ((Finset.Icc 1 N).filter (m < ·)).image (fun n ↦ n - m),
          rexp (-c * (k : ℝ) ^ 2) := by
      rw [sum_image]
      · refine sum_congr rfl fun n hn ↦ ?_
        have hgt := (Finset.mem_filter.mp hn).2
        rw [Nat.cast_sub hgt.le]
      · intro a ha b hb hab
        have ha' := (Finset.mem_filter.mp ha).2
        have hb' := (Finset.mem_filter.mp hb).2
        dsimp only at hab; omega
    rw [himg]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ (Real.exp_pos _).le)
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
    have hn1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
    have hgt := (Finset.mem_filter.mp hn).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsqrt_c : √(π / c) = √π * (N : ℝ) / T := by
    dsimp only [c]
    rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_sq (by positivity), div_div_eq_mul_div]
  have hg := gaussian_sum_Icc_le hc N
  rw [hsqrt_c] at hg
  linarith

-- Gaussian mean square used both here and in the discrete sampling estimate.
theorem integral_norm_dirichletSum_sq_le (N : ℕ) (a : ℕ → ℂ) {T : ℝ} (hT : 1 ≤ T) :
    ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
      10 * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hTpos : 0 < T := by linarith
  set b : ℝ := 1 / (4 * T ^ 2)
  have hb : 0 < b := by positivity
  set S : ℝ → ℂ := fun t ↦ ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)
  have hS_cont : Continuous S := by
    refine continuous_finsetSum _ fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have heq : (fun t : ℝ ↦ a n * (n : ℂ) ^ (-(t : ℂ) * I)) =
        fun t : ℝ ↦ a n * cexp (I * (-(Real.log n) : ℝ) * (t : ℂ)) :=
      funext fun t ↦ by rw [natCast_cpow_neg_mul_I hn1]
    rw [heq]; fun_prop
  have hS_bd : ∀ t : ℝ, ‖S t‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ := fun t ↦
    (norm_sum_le _ _).trans (sum_le_sum fun n hn ↦ by
      rw [norm_mul, norm_natCast_cpow_neg_mul_I (Finset.mem_Icc.mp hn).1, mul_one])
  have hInt_w : Integrable (fun t : ℝ ↦ rexp (-b * t ^ 2) * ‖S t‖ ^ 2) := by
    refine ((integrable_exp_neg_mul_sq hb).mul_const
      ((∑ n ∈ Finset.Icc 1 N, ‖a n‖) ^ 2)).mono'
      (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hS_bd t) 2)
      (Real.exp_pos _).le
  have hstep1 : ∫ t in (-T)..T, ‖S t‖ ^ 2 ≤
      rexp (1 / 4) * ∫ t : ℝ, rexp (-b * t ^ 2) * ‖S t‖ ^ 2 := by
    rw [← MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
    calc ∫ t in Set.Ioc (-T) T, ‖S t‖ ^ 2
        ≤ ∫ t in Set.Ioc (-T) T,
            rexp (1 / 4) * (rexp (-b * t ^ 2) * ‖S t‖ ^ 2) := by
          have hintS : IntegrableOn (fun t : ℝ ↦ ‖S t‖ ^ 2) (Set.Ioc (-T) T) :=
            ((continuous_pow 2).comp hS_cont.norm).continuousOn.integrableOn_Icc.mono_set
              Set.Ioc_subset_Icc_self
          refine setIntegral_mono_on hintS (hInt_w.const_mul _).integrableOn
            measurableSet_Ioc fun t ht ↦ ?_
          have ht2 : t ^ 2 ≤ T ^ 2 := sq_le_sq' (by linarith [ht.1]) ht.2
          have hexp1 : 1 ≤ rexp (1 / 4) * rexp (-b * t ^ 2) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]
            dsimp only [b]
            have hT2 : 0 < 4 * T ^ 2 := by positivity
            have : t ^ 2 / (4 * T ^ 2) ≤ 1 / 4 := by
              rw [div_le_div_iff₀ hT2 (by norm_num)]; linarith
            linarith [show -((1 / (4 * T ^ 2)) * t ^ 2) = -(t ^ 2 / (4 * T ^ 2)) by ring]
          calc ‖S t‖ ^ 2 = 1 * ‖S t‖ ^ 2 := (one_mul _).symm
            _ ≤ (rexp (1 / 4) * rexp (-b * t ^ 2)) * ‖S t‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hexp1 (sq_nonneg _)
            _ = rexp (1 / 4) * (rexp (-b * t ^ 2) * ‖S t‖ ^ 2) := mul_assoc _ _ _
      _ ≤ ∫ t : ℝ, rexp (1 / 4) * (rexp (-b * t ^ 2) * ‖S t‖ ^ 2) :=
          setIntegral_le_integral (hInt_w.const_mul _)
            (Eventually.of_forall fun t ↦ mul_nonneg (Real.exp_pos _).le
              (mul_nonneg (Real.exp_pos _).le (sq_nonneg _)))
  have hterm_int : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N,
      Integrable (fun t : ℝ ↦ (a m * starRingEnd ℂ (a n)) *
        (cexp (I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) *
          cexp (-((b : ℂ)) * (t : ℂ) ^ 2))) := by
    intro m _ n _
    refine ((integrable_exp_neg_mul_sq hb).const_mul (‖a m * starRingEnd ℂ (a n)‖)).mono'
      (by fun_prop) (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, norm_mul, norm_mul,
      show I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ) =
        (((Real.log n - Real.log m) * t : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, norm_cexp_neg_mul_sq, Complex.ofReal_re]
  have hquad_eq : ∀ t : ℝ, ((rexp (-b * t ^ 2) * ‖S t‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (a m * starRingEnd ℂ (a n)) *
        (cexp (I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) *
          cexp (-((b : ℂ)) * (t : ℂ) ^ 2)) := by
    intro t
    have hnormSq : ((‖S t‖ ^ 2 : ℝ) : ℂ) = S t * starRingEnd ℂ (S t) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Complex.ofReal_mul, hnormSq, Complex.ofReal_exp]
    dsimp only [S]
    rw [map_sum, sum_mul, mul_sum]
    refine sum_congr rfl fun m hm ↦ ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun n hn ↦ ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [map_mul, natCast_cpow_neg_mul_I hm1, natCast_cpow_neg_mul_I hn1, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (I * (-(Real.log n) : ℝ) * (t : ℂ)) =
        I * (Real.log n : ℝ) * (t : ℂ) := by
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
      ring
    rw [hconj]
    have hexp_eq : cexp ((-b * t ^ 2 : ℝ) : ℂ) =
        cexp (-((b : ℂ)) * (t : ℂ) ^ 2) := by
      congr 1; push_cast; ring
    rw [hexp_eq]
    have hcomb : cexp (I * (-(Real.log m) : ℝ) * (t : ℂ)) *
        cexp (I * (Real.log n : ℝ) * (t : ℂ)) =
        cexp (I * ((Real.log n - Real.log m : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc cexp (-((b : ℂ)) * (t : ℂ) ^ 2) *
          (a m * cexp (I * (-(Real.log m) : ℝ) * (t : ℂ)) *
            (starRingEnd ℂ (a n) * cexp (I * (Real.log n : ℝ) * (t : ℂ))))
        = (a m * starRingEnd ℂ (a n)) *
            ((cexp (I * (-(Real.log m) : ℝ) * (t : ℂ)) *
              cexp (I * (Real.log n : ℝ) * (t : ℂ))) *
            cexp (-((b : ℂ)) * (t : ℂ) ^ 2)) := by ring
      _ = _ := by rw [hcomb]
  have hval : ∫ t : ℝ, rexp (-b * t ^ 2) * ‖S t‖ ^ 2 ≤
      2 * √π * T * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ‖a m‖ * ‖a n‖ * rexp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) := by
    have hC : ((∫ t : ℝ, rexp (-b * t ^ 2) * ‖S t‖ ^ 2 : ℝ) : ℂ) =
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (a m * starRingEnd ℂ (a n)) *
          ((2 * √π * T * rexp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) : ℝ) : ℂ) := by
      rw [← integral_complex_ofReal]
      simp_rw [hquad_eq]
      rw [integral_finsetSum _ fun m hm ↦ integrable_finsetSum _ fun n hn ↦ hterm_int m hm n hn]
      refine sum_congr rfl fun m hm ↦ ?_
      rw [integral_finsetSum _ fun n hn ↦ hterm_int m hm n hn]
      refine sum_congr rfl fun n _ ↦ ?_
      rw [integral_const_mul, gaussian_fourier_eval hTpos (Real.log n - Real.log m)]
    have hre := congrArg Complex.re hC
    simp only [Complex.ofReal_re] at hre
    rw [hre]
    calc (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (a m * starRingEnd ℂ (a n)) *
            ((2 * √π * T * rexp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) : ℝ) : ℂ)).re
        ≤ ‖∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, (a m * starRingEnd ℂ (a n)) *
            ((2 * √π * T *
              rexp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) : ℝ) : ℂ)‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ‖(a m * starRingEnd ℂ (a n)) *
              ((2 * √π * T *
                rexp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) : ℝ) : ℂ)‖ :=
          (norm_sum_le _ _).trans (sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ = 2 * √π * T * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
            ‖a m‖ * ‖a n‖ * rexp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) := by
          rw [mul_sum]
          refine sum_congr rfl fun m _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun n _ ↦ ?_
          rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
            Real.norm_of_nonneg (by positivity)]
          ring
  have hsymm : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ‖a m‖ * ‖a n‖ * rexp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) ≤
      (1 + √π * (N : ℝ) / T) * ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 := by
    have ham : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ‖a m‖ * ‖a n‖ * rexp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) ≤
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) *
            rexp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) := by
      refine sum_le_sum fun m _ ↦ sum_le_sum fun n _ ↦ ?_
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      nlinarith [sq_nonneg (‖a m‖ - ‖a n‖)]
    refine ham.trans ?_
    have hsplit : ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) *
            rexp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) =
        ∑ m ∈ Finset.Icc 1 N, ‖a m‖ ^ 2 *
          ∑ n ∈ Finset.Icc 1 N, rexp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) := by
      have h1 : ∀ m n : ℕ, ((‖a m‖ ^ 2 + ‖a n‖ ^ 2) / 2) *
          rexp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) =
          (‖a m‖ ^ 2 / 2) * rexp (-(T ^ 2 * (Real.log n - Real.log m) ^ 2)) +
          (‖a n‖ ^ 2 / 2) *
            rexp (-(T ^ 2 * (Real.log m - Real.log n) ^ 2)) := fun m n ↦ by
        rw [show (Real.log m - Real.log n) ^ 2 = (Real.log n - Real.log m) ^ 2 by ring]; ring
      simp_rw [h1, sum_add_distrib]
      rw [sum_comm (s := Finset.Icc 1 N) (t := Finset.Icc 1 N)
        (f := fun m n ↦
          (‖a n‖ ^ 2 / 2) * rexp (-(T ^ 2 * (Real.log m - Real.log n) ^ 2)))]
      rw [← sum_add_distrib]
      refine sum_congr rfl fun m _ ↦ ?_
      rw [← mul_sum]; ring
    rw [hsplit, mul_sum]
    refine sum_le_sum fun m hm ↦ ?_
    rw [mul_comm (1 + √π * (N : ℝ) / T)]
    exact mul_le_mul_of_nonneg_left (sum_exp_log_diff_sq_le hN hTpos hm) (sq_nonneg _)
  have hconst : rexp (1 / 4) * (2 * √π * T * (1 + √π * (N : ℝ) / T)) ≤
      10 * (T + (N : ℝ)) := by
    have hexp4 : rexp (1 / 4) ≤ 4 / 3 := by
      have h1 : (3 / 4 : ℝ) ≤ rexp (-1 / 4) := by
        linarith [Real.add_one_le_exp (-1 / 4 : ℝ)]
      have h2 : (rexp (-1 / 4))⁻¹ ≤ (3 / 4)⁻¹ := inv_anti₀ (by norm_num) h1
      rw [← Real.exp_neg, neg_div, neg_neg] at h2
      linarith
    have hsqrt_le : √π ≤ π := by
      have h1 : 1 ≤ π := by linarith [Real.two_le_pi]
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
    have hmul : 2 * √π * T * (1 + √π * (N : ℝ) / T) =
        2 * √π * T + 2 * π * (N : ℝ) := by
      have hsq : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
      field_simp [hTpos.ne']
      nlinarith
    rw [hmul]
    have hpi_lt : π < 3.15 := Real.pi_lt_d2
    have hbd1 : 2 * √π * T + 2 * π * (N : ℝ) ≤ 2 * π * (T + (N : ℝ)) := by nlinarith
    calc rexp (1 / 4) * (2 * √π * T + 2 * π * (N : ℝ))
        ≤ (4 / 3) * (2 * π * (T + (N : ℝ))) :=
          mul_le_mul hexp4 hbd1 (by positivity) (by norm_num)
      _ ≤ 10 * (T + (N : ℝ)) := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
  calc ∫ t in (-T)..T, ‖S t‖ ^ 2
      ≤ rexp (1 / 4) * ∫ t : ℝ, rexp (-b * t ^ 2) * ‖S t‖ ^ 2 := hstep1
    _ ≤ rexp (1 / 4) * (2 * √π * T * ((1 + √π * (N : ℝ) / T) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (hval.trans (mul_le_mul_of_nonneg_left hsymm (by positivity)))
          (Real.exp_pos _).le
    _ = (rexp (1 / 4) * (2 * √π * T * (1 + √π * (N : ℝ) / T))) *
          ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring
    _ ≤ 10 * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hconst (sum_nonneg fun _ _ ↦ sq_nonneg _)

noncomputable def rectInt (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
    (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
    I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
    I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I))

lemma rectInt_def (f : ℂ → ℂ) (a b c d : ℝ) :
    rectInt f a b c d =
      (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
        (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
        I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I)) := rfl

lemma rectInt_eq_zero_of_diff {f : ℂ → ℂ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (hf : DifferentiableOn ℂ f (Set.Icc a b ×ℂ Set.Icc c d)) :
    rectInt f a b c d = 0 := by
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((a : ℂ) + (c : ℂ) * I) ((b : ℂ) + (d : ℂ) * I)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
    zero_add, Set.uIcc_of_le hab, Set.uIcc_of_le hcd, smul_eq_mul] at h
  exact h hf

lemma rectInt_congr {f g : ℂ → ℂ} {a b c d : ℝ}
    (hbot : ∀ x ∈ Set.uIcc a b, f ((x : ℂ) + (c : ℂ) * I) = g ((x : ℂ) + (c : ℂ) * I))
    (htop : ∀ x ∈ Set.uIcc a b, f ((x : ℂ) + (d : ℂ) * I) = g ((x : ℂ) + (d : ℂ) * I))
    (hright : ∀ y ∈ Set.uIcc c d, f ((b : ℂ) + (y : ℂ) * I) = g ((b : ℂ) + (y : ℂ) * I))
    (hleft : ∀ y ∈ Set.uIcc c d,
      f ((a : ℂ) + (y : ℂ) * I) = g ((a : ℂ) + (y : ℂ) * I)) :
    rectInt f a b c d = rectInt g a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_congr hbot, intervalIntegral.integral_congr htop,
    intervalIntegral.integral_congr hright, intervalIntegral.integral_congr hleft]

lemma rectInt_const_mul (c₀ : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    rectInt (fun z ↦ c₀ * f z) a b c d = c₀ * rectInt f a b c d := by
  dsimp only [rectInt]
  simp only [intervalIntegral.integral_const_mul]
  ring

lemma rectInt_add {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf₁ : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (c : ℂ) * I)) volume a b)
    (hf₂ : IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (d : ℂ) * I)) volume a b)
    (hf₃ : IntervalIntegrable (fun y : ℝ ↦ f ((b : ℂ) + (y : ℂ) * I)) volume c d)
    (hf₄ : IntervalIntegrable (fun y : ℝ ↦ f ((a : ℂ) + (y : ℂ) * I)) volume c d)
    (hg₁ : IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (c : ℂ) * I)) volume a b)
    (hg₂ : IntervalIntegrable (fun x : ℝ ↦ g ((x : ℂ) + (d : ℂ) * I)) volume a b)
    (hg₃ : IntervalIntegrable (fun y : ℝ ↦ g ((b : ℂ) + (y : ℂ) * I)) volume c d)
    (hg₄ : IntervalIntegrable (fun y : ℝ ↦ g ((a : ℂ) + (y : ℂ) * I)) volume c d) :
    rectInt (fun z ↦ f z + g z) a b c d = rectInt f a b c d + rectInt g a b c d := by
  dsimp only [rectInt]
  rw [intervalIntegral.integral_add hf₁ hg₁, intervalIntegral.integral_add hf₂ hg₂,
    intervalIntegral.integral_add hf₃ hg₃, intervalIntegral.integral_add hf₄ hg₄]
  ring

lemma rectInt_inv_sub_sq {p : ℂ} {a b c d : ℝ}
    (ha : p.re ≠ a) (hb : p.re ≠ b) (hc : p.im ≠ c) (hd : p.im ≠ d) :
    rectInt (fun z ↦ ((z - p) ^ 2)⁻¹) a b c d = 0 := by
  have hhoriz : ∀ {y₀ : ℝ}, p.im ≠ y₀ →
      ∫ x : ℝ in a..b, (((x : ℂ) + (y₀ : ℂ) * I - p) ^ 2)⁻¹ =
        -(((b : ℂ) + (y₀ : ℂ) * I - p)⁻¹) -
          -(((a : ℂ) + (y₀ : ℂ) * I - p)⁻¹) := by
    intro y₀ hy₀
    have hne : ∀ x : ℝ, (x : ℂ) + (y₀ : ℂ) * I - p ≠ 0 := fun x h ↦
      hy₀ (by have := congrArg Complex.im h; simp at this; linarith)
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ -(((x : ℂ) + (y₀ : ℂ) * I - p)⁻¹))
      (f' := fun x : ℝ ↦ (((x : ℂ) + (y₀ : ℂ) * I - p) ^ 2)⁻¹) (fun x _ ↦ ?_)
      (Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop)
        fun x ↦ pow_ne_zero 2 (hne x)) a b)
    have h1 : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (y₀ : ℂ) * I - p) 1 x := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((y₀ : ℂ) * I)).sub_const p
    exact (h1.inv (hne x)).neg.congr_deriv (by rw [neg_div, neg_neg, one_div])
  have hvert : ∀ {x₀ : ℝ}, p.re ≠ x₀ →
      I * (∫ y : ℝ in c..d, (((x₀ : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹) =
        -(((x₀ : ℂ) + (d : ℂ) * I - p)⁻¹) -
          -(((x₀ : ℂ) + (c : ℂ) * I - p)⁻¹) := by
    intro x₀ hx₀
    have hne : ∀ y : ℝ, (x₀ : ℂ) + (y : ℂ) * I - p ≠ 0 := fun y h ↦
      hx₀ (by have := congrArg Complex.re h; simp at this; linarith)
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ -(((x₀ : ℂ) + (y : ℂ) * I - p)⁻¹))
      (f' := fun y : ℝ ↦ I * (((x₀ : ℂ) + (y : ℂ) * I - p) ^ 2)⁻¹) (fun y _ ↦ ?_)
      (Continuous.intervalIntegrable (continuous_const.mul
        (Continuous.inv₀ (by fun_prop) fun y ↦ pow_ne_zero 2 (hne y))) c d)
    have h1 : HasDerivAt (fun t : ℝ ↦ (x₀ : ℂ) + (t : ℂ) * I - p) I y := by
      have hm := (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I
      simpa using (hm.const_add (x₀ : ℂ)).sub_const p
    have h2 := (h1.inv (hne y)).neg
    refine h2.congr_deriv ?_
    rw [neg_div, neg_neg, div_eq_mul_inv]
  dsimp only [rectInt]
  rw [hhoriz hc, hhoriz hd, hvert hb, hvert ha]
  ring

lemma rectInt_inv_sub {p : ℂ} {a b c d : ℝ}
    (ha : a < p.re) (hb : p.re < b) (hc : c < p.im) (hd : p.im < d) :
    rectInt (fun z ↦ (z - p)⁻¹) a b c d = 2 * (π : ℂ) * I := by
  set a' : ℝ := a - p.re
  set b' : ℝ := b - p.re
  set c' : ℝ := c - p.im
  set d' : ℝ := d - p.im
  have ha' : a' < 0 := sub_neg.mpr ha
  have hb' : 0 < b' := sub_pos.mpr hb
  have hc' : c' < 0 := sub_neg.mpr hc
  have hd' : 0 < d' := sub_pos.mpr hd
  have hshift_x : ∀ y : ℝ, ∫ x : ℝ in a..b, ((x : ℂ) + (y : ℂ) * I - p)⁻¹ =
      ∫ x : ℝ in a'..b', ((x : ℂ) + ((y - p.im : ℝ) : ℂ) * I)⁻¹ := by
    intro y
    rw [← intervalIntegral.integral_comp_sub_right
      (fun x : ℝ ↦ ((x : ℂ) + ((y - p.im : ℝ) : ℂ) * I)⁻¹) p.re]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    congr 1; apply Complex.ext <;> simp
  have hshift_y : ∀ x : ℝ, ∫ y : ℝ in c..d, ((x : ℂ) + (y : ℂ) * I - p)⁻¹ =
      ∫ y : ℝ in c'..d', (((x - p.re : ℝ) : ℂ) + (y : ℂ) * I)⁻¹ := by
    intro x
    rw [← intervalIntegral.integral_comp_sub_right
      (fun y : ℝ ↦ (((x - p.re : ℝ) : ℂ) + (y : ℂ) * I)⁻¹) p.im]
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    congr 1; apply Complex.ext <;> simp
  have hhoriz : ∀ {y : ℝ}, y ≠ 0 →
      ∫ x : ℝ in a'..b', ((x : ℂ) + (y : ℂ) * I)⁻¹ =
        ((1 / 2 * Real.log (b' ^ 2 + y ^ 2) - 1 / 2 * Real.log (a' ^ 2 + y ^ 2) : ℝ) : ℂ) +
        ((-Real.arctan (b' / y) + Real.arctan (a' / y) : ℝ) : ℂ) * I := by
    intro y hy
    have hpos : ∀ x : ℝ, 0 < x ^ 2 + y ^ 2 := fun x ↦ by positivity
    have hne : ∀ x : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun x h ↦
      hy (by simpa using congrArg Complex.im h)
    set F : ℝ → ℂ := fun x ↦
      ((1 / 2 * Real.log (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((-Real.arctan (x / y) : ℝ) : ℂ) * I
    have hderiv : ∀ x : ℝ, HasDerivAt F (((x : ℂ) + (y : ℂ) * I)⁻¹) x := fun x ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / 2 * Real.log (t ^ 2 + y ^ 2))
          (x / (x ^ 2 + y ^ 2)) x := by
        have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2 + y ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
        have hlog := (hsq.log (hpos x).ne').const_mul (1 / 2 : ℝ)
        refine hlog.congr_deriv ?_; ring
      have hd2 : HasDerivAt (fun t : ℝ ↦ -Real.arctan (t / y)) (-y / (x ^ 2 + y ^ 2)) x := by
        have hdiv : HasDerivAt (fun t : ℝ ↦ t / y) (1 / y) x := by
          simpa using (hasDerivAt_id x).div_const y
        have harc1 : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / y))
            (1 / (1 + (x / y) ^ 2) * (1 / y)) x :=
          HasDerivAt.comp (h₂ := Real.arctan) x (Real.hasDerivAt_arctan (x / y)) hdiv
        have harc : HasDerivAt (fun t : ℝ ↦ -Real.arctan (t / y))
            (-(1 / (1 + (x / y) ^ 2) * (1 / y))) x := harc1.neg
        refine harc.congr_deriv ?_
        have hden : x ^ 2 + y ^ 2 ≠ 0 := (hpos x).ne'
        field_simp [hy, hden]; ring
      have hdC : HasDerivAt F
          (((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((-y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) x := by
        have h1 : HasDerivAt (fun t : ℝ ↦ ((1 / 2 * Real.log (t ^ 2 + y ^ 2) : ℝ) : ℂ))
            ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) x :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd1
        have h2 : HasDerivAt (fun t : ℝ ↦ ((-Real.arctan (t / y) : ℝ) : ℂ) * I)
            (((-y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) x :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hd2).mul_const I
        exact h1.add h2
      refine hdC.congr_deriv ?_
      refine eq_inv_of_mul_eq_one_left ?_
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          Complex.one_re, Complex.one_im, mul_one, mul_zero, sub_zero, add_zero, zero_add]
      · field_simp [(hpos x).ne']; ring
      · field_simp [(hpos x).ne']; ring
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := a') (b := b')
      (fun x _ ↦ hderiv x)
      (Continuous.intervalIntegrable (Continuous.inv₀ (by fun_prop) hne) a' b')
    rw [hftc]; dsimp only [F]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
    ring
  have hvert : ∀ {x : ℝ}, x ≠ 0 →
      I * (∫ y : ℝ in c'..d', ((x : ℂ) + (y : ℂ) * I)⁻¹) =
        ((1 / 2 * Real.log (x ^ 2 + d' ^ 2) - 1 / 2 * Real.log (x ^ 2 + c' ^ 2) : ℝ) : ℂ) +
        ((Real.arctan (d' / x) - Real.arctan (c' / x) : ℝ) : ℂ) * I := by
    intro x hx
    have hpos : ∀ y : ℝ, 0 < x ^ 2 + y ^ 2 := fun y ↦ by positivity
    have hne : ∀ y : ℝ, (x : ℂ) + (y : ℂ) * I ≠ 0 := fun y h ↦
      hx (by simpa using congrArg Complex.re h)
    set F : ℝ → ℂ := fun y ↦
      ((1 / 2 * Real.log (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((Real.arctan (y / x) : ℝ) : ℂ) * I
    have hderiv : ∀ y : ℝ, HasDerivAt F (I * ((x : ℂ) + (y : ℂ) * I)⁻¹) y := fun y ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 1 / 2 * Real.log (x ^ 2 + t ^ 2))
          (y / (x ^ 2 + y ^ 2)) y := by
        have hsq : HasDerivAt (fun t : ℝ ↦ x ^ 2 + t ^ 2) (2 * y) y := by
          simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
        have hlog := (hsq.log (hpos y).ne').const_mul (1 / 2 : ℝ)
        refine hlog.congr_deriv ?_; ring
      have hd2 : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / x)) (x / (x ^ 2 + y ^ 2)) y := by
        have hdiv : HasDerivAt (fun t : ℝ ↦ t / x) (1 / x) y := by
          simpa using (hasDerivAt_id y).div_const x
        have harc : HasDerivAt (fun t : ℝ ↦ Real.arctan (t / x))
            (1 / (1 + (y / x) ^ 2) * (1 / x)) y :=
          HasDerivAt.comp (h₂ := Real.arctan) y (Real.hasDerivAt_arctan (y / x)) hdiv
        refine harc.congr_deriv ?_
        have hden : x ^ 2 + y ^ 2 ≠ 0 := (hpos y).ne'
        field_simp [hx, hden]
      have hdC : HasDerivAt F
          (((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) + ((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) y := by
        have h1 : HasDerivAt (fun t : ℝ ↦ ((1 / 2 * Real.log (x ^ 2 + t ^ 2) : ℝ) : ℂ))
            ((y / (x ^ 2 + y ^ 2) : ℝ) : ℂ) y :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd1
        have h2 : HasDerivAt (fun t : ℝ ↦ ((Real.arctan (t / x) : ℝ) : ℂ) * I)
            (((x / (x ^ 2 + y ^ 2) : ℝ) : ℂ) * I) y :=
          (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd2).mul_const I
        exact h1.add h2
      refine hdC.congr_deriv ?_
      rw [← div_eq_mul_inv, eq_div_iff (hne y)]
      apply Complex.ext <;>
        simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
          mul_one, mul_zero, sub_zero, add_zero, zero_add]
      · field_simp [(hpos y).ne']; ring
      · field_simp [(hpos y).ne']; ring
    rw [← intervalIntegral.integral_const_mul]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := c') (b := d')
      (fun y _ ↦ hderiv y)
      (Continuous.intervalIntegrable
        (continuous_const.mul (Continuous.inv₀ (by fun_prop) hne)) c' d')
    rw [hftc]; dsimp only [F]
    apply Complex.ext <;>
      simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add]
  dsimp only [rectInt]
  rw [hshift_x c, hshift_x d, hshift_y b, hshift_y a]
  change (∫ x : ℝ in a'..b', ((x : ℂ) + (c' : ℂ) * I)⁻¹) -
      (∫ x : ℝ in a'..b', ((x : ℂ) + (d' : ℂ) * I)⁻¹) +
      I * (∫ y : ℝ in c'..d', ((b' : ℂ) + (y : ℂ) * I)⁻¹) -
      I * (∫ y : ℝ in c'..d', ((a' : ℂ) + (y : ℂ) * I)⁻¹) = 2 * (π : ℂ) * I
  rw [hhoriz hc'.ne, hhoriz hd'.ne', hvert hb'.ne', hvert ha'.ne]
  have h1 : Real.arctan (d' / b') = π / 2 - Real.arctan (b' / d') := by
    simpa [inv_div] using Real.arctan_inv_of_pos (div_pos hb' hd')
  have h2 : Real.arctan (c' / a') = π / 2 - Real.arctan (a' / c') := by
    simpa [inv_div] using Real.arctan_inv_of_pos (div_pos_of_neg_of_neg ha' hc')
  have h3 : Real.arctan (d' / a') = -(π / 2) - Real.arctan (a' / d') := by
    simpa [inv_div] using Real.arctan_inv_of_neg (div_neg_of_neg_of_pos ha' hd')
  have h4 : Real.arctan (c' / b') = -(π / 2) - Real.arctan (b' / c') := by
    simpa [inv_div] using Real.arctan_inv_of_neg (div_neg_of_pos_of_neg hb' hc')
  rw [show (2 : ℂ) * (π : ℂ) * I = ((2 * π : ℝ) : ℂ) * I by push_cast; ring]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, sub_zero, add_zero]
    ring
  · simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, mul_one, add_zero, zero_add]
    linarith

lemma rectInt_add_continuous {f g : ℂ → ℂ} {a b c d : ℝ}
    (hf : ContinuousOn f (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d))
    (hg : ContinuousOn g (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d)) :
    rectInt (fun z ↦ f z + g z) a b c d = rectInt f a b c d + rectInt g a b c d := by
  have hi : ∀ {h : ℂ → ℂ},
      ContinuousOn h (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d) →
      (IntervalIntegrable (fun x : ℝ ↦ h ((x : ℂ) + (c : ℂ) * I)) volume a b) ∧
      (IntervalIntegrable (fun x : ℝ ↦ h ((x : ℂ) + (d : ℂ) * I)) volume a b) ∧
      (IntervalIntegrable (fun y : ℝ ↦ h ((b : ℂ) + (y : ℂ) * I)) volume c d) ∧
      (IntervalIntegrable (fun y : ℝ ↦ h ((a : ℂ) + (y : ℂ) * I)) volume c d) := fun hh ↦
    ⟨(hh.comp (by fun_prop) fun x hx ↦
        Or.inl ⟨by simpa using hx, by simp⟩).intervalIntegrable,
      (hh.comp (by fun_prop) fun x hx ↦
        Or.inl ⟨by simpa using hx, by simp⟩).intervalIntegrable,
      (hh.comp (by fun_prop) fun y hy ↦
        Or.inr ⟨by simp, by simpa using hy⟩).intervalIntegrable,
      (hh.comp (by fun_prop) fun y hy ↦
        Or.inr ⟨by simp, by simpa using hy⟩).intervalIntegrable⟩
  obtain ⟨f1, f2, f3, f4⟩ := hi hf
  obtain ⟨g1, g2, g3, g4⟩ := hi hg
  exact rectInt_add f1 f2 f3 f4 g1 g2 g3 g4

lemma continuousOn_rectEdges_inv_sub {p : ℂ} {a b c d : ℝ}
    (ha : p.re ≠ a) (hb : p.re ≠ b) (hc : p.im ≠ c) (hd : p.im ≠ d) :
    ContinuousOn (fun z : ℂ ↦ (z - p)⁻¹)
      (Set.uIcc a b ×ℂ {c, d} ∪ {a, b} ×ℂ Set.uIcc c d) := by
  refine ContinuousOn.inv₀ (by fun_prop) fun z hz h0 ↦ ?_
  have hzp : z = p := sub_eq_zero.mp h0
  subst hzp
  simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with ⟨_, h | h⟩ | ⟨h | h, _⟩
  · exact hc h
  · exact hd h
  · exact ha h
  · exact hb h
end FourthMomentRZ

-- Divisor sums and mean squares of the two parts of the Dirichlet series for ζ².
namespace PaperLib.RiemannZeta

def divCount (n : ℕ) : ℕ := (Nat.divisors n).card

@[simp] lemma divCount_zero : divCount 0 = 0 := by simp [divCount]

@[simp] lemma divCount_one : divCount 1 = 1 := by simp [divCount]

lemma divCount_eq_sigma_zero (n : ℕ) : divCount n = ArithmeticFunction.sigma 0 n := by
  rw [divCount, ArithmeticFunction.sigma_zero_apply]

lemma divCount_mul_le (a b : ℕ) : divCount (a * b) ≤ divCount a * divCount b := by
  unfold divCount; rw [Nat.divisors_mul]; exact Finset.card_mul_le

lemma harmonic_sum_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log N := by
  simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log N

lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / √n ≤ 2 * √N := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega)]
    have hstep : (1 : ℝ) / √((k + 1 : ℕ) : ℝ) ≤
        2 * (√((k + 1 : ℕ) : ℝ) - √k) := by
      have hpos : 0 < √((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega))
      have hle : √k ≤ √((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (Nat.cast_le.mpr (by omega))
      rw [div_le_iff₀ hpos]
      have hsq : √((k + 1 : ℕ) : ℝ) ^ 2 - √k ^ 2 = 1 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _),
          Nat.cast_add, Nat.cast_one]; ring
      nlinarith [Real.sqrt_nonneg (k : ℝ)]
    linarith

private lemma sum_Icc_divisors_eq (N : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Nat.divisors n, g d (n / d) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a), g a b := by
  rw [← sum_sigma (f := fun p : Σ _n : ℕ, ℕ ↦ g p.2 (p.1 / p.2)),
    ← sum_sigma (f := fun q : Σ _a : ℕ, ℕ ↦ g q.1 q.2)]
  refine sum_nbij' (fun p : Σ _n : ℕ, ℕ ↦ (⟨p.2, p.1 / p.2⟩ : Σ _a : ℕ, ℕ))
    (fun q : Σ _a : ℕ, ℕ ↦ (⟨q.1 * q.2, q.1⟩ : Σ _n : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨hn, hd⟩
    rcases Finset.mem_Icc.mp hn with ⟨hn1, hnN⟩
    rcases Nat.mem_divisors.mp hd with ⟨hdn, _⟩
    have hd_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hd_le : p.2 ≤ p.1 := Nat.le_of_dvd (by omega) hdn
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le.trans hnN⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos hd_le hd_pos, Nat.div_le_div_right hnN⟩⟩
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨ha, hb⟩
    rcases Finset.mem_Icc.mp ha with ⟨ha1, _⟩
    rcases Finset.mem_Icc.mp hb with ⟨hb1, hbN⟩
    have hmul_pos : 1 ≤ q.1 * q.2 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hmul_le : q.1 * q.2 ≤ N :=
      (Nat.mul_le_mul_left q.1 hbN).trans (Nat.mul_div_le N q.1)
    exact Finset.mem_sigma.mpr ⟨Finset.mem_Icc.mpr ⟨hmul_pos, hmul_le⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right q.1 q.2, Nat.ne_of_gt hmul_pos⟩⟩
  · intro p hp
    rcases Finset.mem_sigma.mp hp with ⟨_, hd⟩
    exact Sigma.ext (Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1) (heq_of_eq rfl)
  · intro q hq
    rcases Finset.mem_sigma.mp hq with ⟨ha, _⟩
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left q.2 (Finset.mem_Icc.mp ha).1))
  · intro _ _; rfl

lemma sum_divCount_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) / (n : ℝ) ≤ (1 + Real.log N) ^ 2 := by
  have heq : ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) / (n : ℝ) =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a),
        ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (b : ℝ)) := by
    rw [← sum_Icc_divisors_eq]
    refine sum_congr rfl fun n _ ↦ ?_
    have hterm : ∀ d ∈ Nat.divisors n,
        ((1 : ℝ) / (d : ℝ)) * ((1 : ℝ) / ((n / d : ℕ) : ℝ)) =
          (1 : ℝ) / (n : ℝ) := fun d hd ↦ by
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      rw [← mul_div_mul_comm, mul_one, ← Nat.cast_mul, hmul]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, divCount, mul_one_div]
  rw [heq]
  calc ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a),
        ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (b : ℝ))
      ≤ ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 N,
        ((1 : ℝ) / (a : ℝ)) * ((1 : ℝ) / (b : ℝ)) :=
        sum_le_sum fun a _ ↦
          sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.div_le_self N a))
            fun _ _ _ ↦ by positivity
    _ = (∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ)) ^ 2 := by
        simp_rw [← mul_sum, ← sum_mul, sq]
    _ ≤ (1 + Real.log N) ^ 2 :=
        pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) (harmonic_sum_le N) 2

lemma sum_divCount_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ≤ (N : ℝ) * (1 + Real.log N) := by
  have heq : ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) =
      ∑ a ∈ Finset.Icc 1 N, ∑ _b ∈ Finset.Icc 1 (N / a), (1 : ℝ) := by
    rw [← sum_Icc_divisors_eq]
    exact sum_congr rfl fun _ _ ↦ by simp [divCount]
  rw [heq]
  calc ∑ a ∈ Finset.Icc 1 N, ∑ _b ∈ Finset.Icc 1 (N / a), (1 : ℝ)
      = ∑ a ∈ Finset.Icc 1 N, ((N / a : ℕ) : ℝ) := by simp
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (N : ℝ) * ((1 : ℝ) / (a : ℝ)) := by
        refine sum_le_sum fun a ha ↦ ?_
        have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
        rw [mul_one_div, le_div_iff₀ ha_pos]
        exact_mod_cast (Nat.div_mul_le_self N a)
    _ = (N : ℝ) * ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ) := (mul_sum _ _ _).symm
    _ ≤ (N : ℝ) * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le N) (Nat.cast_nonneg N)

lemma sum_divCount_div_sqrt_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) / √n ≤
      2 * √N * (1 + Real.log N) := by
  have heq : ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) / √n =
      ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a),
        ((1 : ℝ) / √a) * ((1 : ℝ) / √b) := by
    rw [← sum_Icc_divisors_eq]
    refine sum_congr rfl fun n _ ↦ ?_
    have hterm : ∀ d ∈ Nat.divisors n,
        ((1 : ℝ) / √d) * ((1 : ℝ) / √((n / d : ℕ) : ℝ)) =
          (1 : ℝ) / √n := fun d hd ↦ by
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
      rw [← mul_div_mul_comm, mul_one, ← Real.sqrt_mul (Nat.cast_nonneg d), ← Nat.cast_mul, hmul]
    rw [sum_congr rfl hterm, sum_const, nsmul_eq_mul, divCount, mul_one_div]
  rw [heq]
  calc ∑ a ∈ Finset.Icc 1 N, ∑ b ∈ Finset.Icc 1 (N / a),
        ((1 : ℝ) / √a) * ((1 : ℝ) / √b)
      = ∑ a ∈ Finset.Icc 1 N, ((1 : ℝ) / √a) *
          ∑ b ∈ Finset.Icc 1 (N / a), (1 : ℝ) / √b :=
        sum_congr rfl fun _ _ ↦ (mul_sum _ _ _).symm
    _ ≤ ∑ a ∈ Finset.Icc 1 N, ((1 : ℝ) / √a) * (2 * √(N / a : ℕ)) :=
        sum_le_sum fun a _ ↦
          mul_le_mul_of_nonneg_left (sum_inv_sqrt_le (N / a)) (by positivity)
    _ ≤ ∑ a ∈ Finset.Icc 1 N, (2 * √N) * ((1 : ℝ) / (a : ℝ)) := by
        refine sum_le_sum fun a ha ↦ ?_
        have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
        have hdiv : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ ha_pos]; exact_mod_cast (Nat.div_mul_le_self N a)
        have hsq : √(N / a : ℕ) ≤ √N / √a := by
          rw [← Real.sqrt_div (Nat.cast_nonneg N)]; exact Real.sqrt_le_sqrt hdiv
        calc ((1 : ℝ) / √a) * (2 * √(N / a : ℕ))
            ≤ ((1 : ℝ) / √a) * (2 * (√N / √a)) := by gcongr
          _ = (2 * √N) * ((1 : ℝ) / (√a * √a)) := by ring
          _ = (2 * √N) * ((1 : ℝ) / (a : ℝ)) := by rw [Real.mul_self_sqrt ha_pos.le]
    _ = 2 * √N * ∑ a ∈ Finset.Icc 1 N, (1 : ℝ) / (a : ℝ) := (mul_sum _ _ _).symm
    _ ≤ 2 * √N * (1 + Real.log N) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le N) (by positivity)

lemma sum_divCount_sq_mul_le (N : ℕ) {f : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n)
    (hf_mul : ∀ a b, 1 ≤ a → 1 ≤ b → f (a * b) = f a * f b) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ^ 2 * f n ≤
      ∑ a ∈ Finset.Icc 1 N, ((divCount a : ℝ) * f a) *
        ∑ b ∈ Finset.Icc 1 (N / a), (divCount b : ℝ) * f b := by
  have hstep1 : ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ^ 2 * f n ≤
      ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Nat.divisors n,
        ((divCount d : ℝ) * f d) * ((divCount (n / d) : ℝ) * f (n / d)) := by
    calc ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ^ 2 * f n
        = ∑ n ∈ Finset.Icc 1 N, ∑ _d ∈ Nat.divisors n, (divCount n : ℝ) * f n :=
          sum_congr rfl fun n _ ↦ by
            rw [sum_const, nsmul_eq_mul, divCount, sq, mul_assoc]
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Nat.divisors n,
            ((divCount d : ℝ) * f d) * ((divCount (n / d) : ℝ) * f (n / d)) := by
          refine sum_le_sum fun n hn ↦ sum_le_sum fun d hd ↦ ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
          have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
          have hq1 : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd1
          have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
          have hfn : f n = f d * f (n / d) := by
            rw [← hf_mul d (n / d) hd1 hq1, hmul]
          have hdc : (divCount n : ℝ) ≤ (divCount d : ℝ) * (divCount (n / d) : ℝ) := by
            have h := divCount_mul_le d (n / d)
            rw [hmul] at h; exact_mod_cast h
          rw [hfn]
          calc (divCount n : ℝ) * (f d * f (n / d))
              ≤ ((divCount d : ℝ) * (divCount (n / d) : ℝ)) * (f d * f (n / d)) :=
                mul_le_mul_of_nonneg_right hdc (mul_nonneg (hf_nn d) (hf_nn (n / d)))
            _ = ((divCount d : ℝ) * f d) * ((divCount (n / d) : ℝ) * f (n / d)) := by ring
  refine hstep1.trans_eq ?_
  rw [sum_Icc_divisors_eq N (fun a b ↦ ((divCount a : ℝ) * f a) * ((divCount b : ℝ) * f b))]
  exact sum_congr rfl fun a _ ↦ (mul_sum _ _ _).symm

lemma sum_divCount_sq_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ^ 2 / (n : ℝ) ≤ (1 + Real.log N) ^ 4 := by
  have h1 := sum_divCount_sq_mul_le N (f := fun n ↦ (1 : ℝ) / (n : ℝ)) (fun _ ↦ by positivity)
    fun a b _ _ ↦ by rw [Nat.cast_mul]; field_simp
  simp_rw [mul_one_div] at h1
  refine h1.trans ?_
  calc ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / (a : ℝ) *
        ∑ b ∈ Finset.Icc 1 (N / a), (divCount b : ℝ) / (b : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / (a : ℝ) *
          ∑ b ∈ Finset.Icc 1 N, (divCount b : ℝ) / (b : ℝ) :=
        sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
          (sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (Nat.div_le_self N a)) fun _ _ _ ↦ by positivity)
          (by positivity)
    _ = (∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / (a : ℝ)) ^ 2 := by rw [← sum_mul, sq]
    _ ≤ ((1 + Real.log N) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ by positivity) (sum_divCount_div_le N hN) 2
    _ = (1 + Real.log N) ^ 4 := by ring

lemma sum_divCount_sq_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ^ 2 ≤ (N : ℝ) * (1 + Real.log N) ^ 3 := by
  have h1 := sum_divCount_sq_mul_le N (f := fun _ ↦ (1 : ℝ)) (fun _ ↦ zero_le_one)
    fun _ _ _ _ ↦ (mul_one 1).symm
  simp_rw [mul_one] at h1
  refine h1.trans ?_
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  calc ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) * ∑ b ∈ Finset.Icc 1 (N / a), (divCount b : ℝ)
      ≤ ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) * ((N : ℝ) / (a : ℝ) * (1 + Real.log N)) := by
        refine sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have hq1 : 1 ≤ N / a := Nat.div_pos (Finset.mem_Icc.mp ha).2 ha1
        have hdiv : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr ha1)]; exact_mod_cast (Nat.div_mul_le_self N a)
        have hlg : Real.log ((N / a : ℕ) : ℝ) ≤ Real.log N :=
          Real.log_le_log (Nat.cast_pos.mpr hq1) (Nat.cast_le.mpr (Nat.div_le_self N a))
        calc ∑ b ∈ Finset.Icc 1 (N / a), (divCount b : ℝ)
            ≤ ((N / a : ℕ) : ℝ) * (1 + Real.log (N / a : ℕ)) := sum_divCount_le (N / a) hq1
          _ ≤ ((N : ℝ) / (a : ℝ)) * (1 + Real.log N) :=
              mul_le_mul hdiv (by linarith) (by positivity) (by positivity)
    _ = (N : ℝ) * (1 + Real.log N) * ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / (a : ℝ) := by
        rw [mul_sum]; refine sum_congr rfl fun a _ ↦ by ring
    _ ≤ (N : ℝ) * (1 + Real.log N) * (1 + Real.log N) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_divCount_div_le N hN) (by positivity)
    _ = (N : ℝ) * (1 + Real.log N) ^ 3 := by ring

lemma sum_divCount_sq_div_sqrt_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (divCount n : ℝ) ^ 2 / √n ≤
      2 * √N * (1 + Real.log N) ^ 3 := by
  have h1 := sum_divCount_sq_mul_le N (f := fun n ↦ (1 : ℝ) / √n)
    (fun _ ↦ by positivity) fun a b _ _ ↦ by
      rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg a), div_mul_div_comm, one_mul]
  simp_rw [mul_one_div] at h1
  refine h1.trans ?_
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (Nat.one_le_cast.mpr hN)
  calc ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / √a *
        ∑ b ∈ Finset.Icc 1 (N / a), (divCount b : ℝ) / √b
      ≤ ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / √a *
          (2 * (√N / √a) * (1 + Real.log N)) := by
        refine sum_le_sum fun a ha ↦ mul_le_mul_of_nonneg_left ?_ (by positivity)
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have hq1 : 1 ≤ N / a := Nat.div_pos (Finset.mem_Icc.mp ha).2 ha1
        have hdiv : ((N / a : ℕ) : ℝ) ≤ (N : ℝ) / (a : ℝ) := by
          rw [le_div_iff₀ (Nat.cast_pos.mpr ha1)]; exact_mod_cast (Nat.div_mul_le_self N a)
        have hsq : √(N / a : ℕ) ≤ √N / √a := by
          rw [← Real.sqrt_div (Nat.cast_nonneg N)]; exact Real.sqrt_le_sqrt hdiv
        have hlg : Real.log ((N / a : ℕ) : ℝ) ≤ Real.log N :=
          Real.log_le_log (Nat.cast_pos.mpr hq1) (Nat.cast_le.mpr (Nat.div_le_self N a))
        calc ∑ b ∈ Finset.Icc 1 (N / a), (divCount b : ℝ) / √b
            ≤ 2 * √(N / a : ℕ) * (1 + Real.log (N / a : ℕ)) :=
              sum_divCount_div_sqrt_le (N / a) hq1
          _ ≤ 2 * (√N / √a) * (1 + Real.log N) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hsq zero_le_two) (by linarith)
                (by positivity) (by positivity)
    _ = 2 * √N * (1 + Real.log N) *
          ∑ a ∈ Finset.Icc 1 N, (divCount a : ℝ) / (a : ℝ) := by
        rw [mul_sum]
        refine sum_congr rfl fun a _ ↦ ?_
        calc (divCount a : ℝ) / √a *
              (2 * (√N / √a) * (1 + Real.log N))
            = 2 * √N * (1 + Real.log N) *
                ((divCount a : ℝ) / (√a * √a)) := by ring
          _ = 2 * √N * (1 + Real.log N) * ((divCount a : ℝ) / (a : ℝ)) := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg a)]
    _ ≤ 2 * √N * (1 + Real.log N) * (1 + Real.log N) ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_divCount_div_le N hN) (by positivity)
    _ = 2 * √N * (1 + Real.log N) ^ 3 := by ring

noncomputable def headDiv (M : ℕ) (z : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 M, (divCount n : ℂ) * (n : ℂ) ^ (-z)

@[simp] lemma headDiv_zero (z : ℂ) : headDiv 0 z = 0 := by simp [headDiv]

noncomputable def tailDiv (M : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℕ, if M < n then (divCount n : ℂ) * (n : ℂ) ^ (-z) else 0

lemma norm_nat_cpow_eq {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    ‖(n : ℂ) ^ z‖ = (n : ℝ) ^ z.re := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hn)]

lemma differentiable_headDiv (M : ℕ) : Differentiable ℂ (headDiv M) := fun z ↦ by
  change DifferentiableAt ℂ (fun w : ℂ ↦ ∑ n ∈ Finset.Icc 1 M, (divCount n : ℂ) * (n : ℂ) ^ (-w)) z
  refine DifferentiableAt.fun_sum fun n hn ↦ (differentiableAt_const _).mul ?_
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
  exact differentiableAt_id.neg.const_cpow (Or.inl hn_ne)

lemma norm_headDiv_le_of_re_nonneg {M : ℕ} (hM : 1 ≤ M) {z : ℂ} (hz : 0 ≤ z.re) :
    ‖headDiv M z‖ ≤ (M : ℝ) * (1 + Real.log M) := by
  dsimp only [headDiv]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.Icc 1 M, ‖(divCount n : ℂ) * (n : ℂ) ^ (-z)‖
      ≤ ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) := sum_le_sum fun n hn ↦ by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        rw [norm_mul, Complex.norm_natCast, norm_nat_cpow_eq hn1, Complex.neg_re]
        exact mul_le_of_le_one_right (Nat.cast_nonneg _)
          (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hn1) (by linarith))
    _ ≤ (M : ℝ) * (1 + Real.log M) := sum_divCount_le M hM

private lemma summable_divCount_mul_cpow {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ ↦ ‖(divCount n : ℂ) * (n : ℂ) ^ (-s)‖) ∧
      (riemannZeta s) ^ 2 = ∑' n : ℕ, (divCount n : ℂ) * (n : ℂ) ^ (-s) := by
  have hs0 : s ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hs; linarith
  have h1s : Summable (fun n : ℕ ↦ ‖(n : ℂ) ^ (-s)‖) := by
    refine (Real.summable_nat_rpow_inv.mpr hs).congr fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn
      simp [Complex.zero_cpow (neg_ne_zero.mpr hs0), Real.zero_rpow (by linarith : s.re ≠ 0)]
    · rw [norm_nat_cpow_eq (Nat.pos_of_ne_zero hn), Complex.neg_re,
        Real.rpow_neg (Nat.cast_nonneg n)]
  have hprod_norm : Summable (fun p : ℕ × ℕ ↦ ‖(p.1 : ℂ) ^ (-s) * (p.2 : ℂ) ^ (-s)‖) := by
    simp_rw [norm_mul]
    exact h1s.mul_of_nonneg h1s (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hprod : Summable (fun p : ℕ × ℕ ↦ (p.1 : ℂ) ^ (-s) * (p.2 : ℂ) ^ (-s)) :=
    hprod_norm.of_norm
  have E : ∀ n, n ≠ 0 → (Nat.divisors n) ≃ {p : ℕ × ℕ // p.1 * p.2 = n} := fun n hn ↦
    { toFun := fun d ↦ ⟨(d.1, n / d.1), Nat.mul_div_cancel' (Nat.mem_divisors.mp d.2).1⟩
      invFun := fun p ↦ ⟨p.1.1, Nat.mem_divisors.mpr ⟨⟨p.1.2, p.2.symm⟩, hn⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun p ↦ Subtype.ext <| Prod.ext rfl <| by
        dsimp only
        have hp1 : 0 < p.1.1 := Nat.pos_of_ne_zero fun h0 ↦ hn (by rw [← p.2, h0, zero_mul])
        exact Nat.div_eq_of_eq_mul_right hp1 p.2.symm }
  have hfiber_zero : ∀ p : {p : ℕ × ℕ // p.1 * p.2 = 0},
      (p.1.1 : ℂ) ^ (-s) * (p.1.2 : ℂ) ^ (-s) = 0 := fun p ↦ by
    rcases mul_eq_zero.mp p.2 with h1 | h2
    · rw [h1, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr hs0), zero_mul]
    · rw [h2, Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr hs0), mul_zero]
  have hfiber : ∀ n : ℕ, ∑' p : {p : ℕ × ℕ // p.1 * p.2 = n},
      (p.1.1 : ℂ) ^ (-s) * (p.1.2 : ℂ) ^ (-s) = (divCount n : ℂ) * (n : ℂ) ^ (-s) := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; rw [divCount_zero, Nat.cast_zero, zero_mul]
      rw [tsum_congr hfiber_zero, tsum_zero]
    · set e := E n hn
      rw [← Equiv.tsum_eq e, tsum_fintype]
      have hterm : ∀ d : Nat.divisors n,
          ((e d).1.1 : ℂ) ^ (-s) * ((e d).1.2 : ℂ) ^ (-s) = (n : ℂ) ^ (-s) := fun d ↦ by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          ← Complex.ofReal_mul, ← Nat.cast_mul, show (e d).1.1 * (e d).1.2 = n from (e d).2,
          Complex.ofReal_natCast]
      simp_rw [hterm, sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul, divCount]
  have hfiber_norm : ∀ n : ℕ, ∑' p : {p : ℕ × ℕ // p.1 * p.2 = n},
      ‖(p.1.1 : ℂ) ^ (-s) * (p.1.2 : ℂ) ^ (-s)‖ = ‖(divCount n : ℂ) * (n : ℂ) ^ (-s)‖ := fun n ↦ by
    by_cases hn : n = 0
    · subst hn; rw [divCount_zero, Nat.cast_zero, zero_mul, norm_zero]
      rw [tsum_congr fun p ↦ by rw [hfiber_zero p, norm_zero], tsum_zero]
    · set e := E n hn
      rw [← Equiv.tsum_eq e, tsum_fintype]
      have hterm : ∀ d : Nat.divisors n,
          ‖((e d).1.1 : ℂ) ^ (-s) * ((e d).1.2 : ℂ) ^ (-s)‖ = ‖(n : ℂ) ^ (-s)‖ := fun d ↦ by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          ← Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
          ← Complex.ofReal_mul, ← Nat.cast_mul, show (e d).1.1 * (e d).1.2 = n from (e d).2,
          Complex.ofReal_natCast]
      simp_rw [hterm, sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul,
        norm_mul, Complex.norm_natCast, divCount]
  set eF := Equiv.sigmaFiberEquiv (fun p : ℕ × ℕ ↦ p.1 * p.2)
  refine ⟨?_, ?_⟩
  · have hsig_norm := (eF.hasSum_iff.mpr hprod_norm.hasSum).sigma fun n ↦
      (hprod_norm.comp_injective Subtype.val_injective).hasSum
    exact hsig_norm.summable.congr hfiber_norm
  · rw [sq, zeta_eq_tsum_one_div_nat_cpow hs]
    have hrew : (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ s) = fun n : ℕ ↦ (n : ℂ) ^ (-s) :=
      funext fun n ↦ by rw [one_div, Complex.cpow_neg]
    have hsig := (eF.hasSum_iff.mpr hprod.hasSum).sigma fun n ↦
      (hprod.comp_injective Subtype.val_injective).hasSum
    rw [hrew, Summable.tsum_mul_tsum h1s.of_norm h1s.of_norm hprod, ← hsig.tsum_eq]
    exact tsum_congr hfiber

lemma summable_divCount_div_rpow {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ ↦ (divCount n : ℝ) / (n : ℝ) ^ σ) := by
  have hsn : Summable (fun n : ℕ ↦ ‖(divCount n : ℂ) * (n : ℂ) ^ (-(σ : ℂ))‖) :=
    (summable_divCount_mul_cpow (s := (σ : ℂ)) (by simpa using hσ)).1
  refine hsn.congr fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp [divCount_zero]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    rw [norm_mul, Complex.norm_natCast, norm_nat_cpow_eq hn1, Complex.neg_re,
      Complex.ofReal_re, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]

lemma riemannZeta_sq_eq_headDiv_add_tailDiv (M : ℕ) {s : ℂ} (hs : 1 < s.re) :
    (riemannZeta s) ^ 2 = headDiv M s + tailDiv M s := by
  obtain ⟨hsn, hsq⟩ := summable_divCount_mul_cpow hs
  rw [hsq]
  have hsum : Summable (fun n : ℕ ↦ (divCount n : ℂ) * (n : ℂ) ^ (-s)) := hsn.of_norm
  rw [← hsum.sum_add_tsum_compl (s := Finset.Icc 1 M)]
  congr 1
  dsimp only [tailDiv]
  rw [tsum_subtype (Finset.Icc 1 M : Set ℕ)ᶜ (fun n : ℕ ↦ (divCount n : ℂ) * (n : ℂ) ^ (-s))]
  refine tsum_congr fun n ↦ ?_
  by_cases hn0 : n = 0
  · subst hn0; simp [divCount_zero]
  · have hiff : (n ∈ ((Finset.Icc 1 M : Set ℕ)ᶜ)) ↔ M < n := by
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_Icc]; omega
    simp only [Set.indicator, hiff]

lemma norm_tailDiv_le (M : ℕ) {σ : ℝ} (hσ : 1 < σ) {z : ℂ} (hz : σ ≤ z.re) :
    ‖tailDiv M z‖ ≤ ∑' n : ℕ, (divCount n : ℝ) / (n : ℝ) ^ σ := by
  have hsn : Summable (fun n : ℕ ↦ (divCount n : ℝ) / (n : ℝ) ^ σ) :=
    summable_divCount_div_rpow hσ
  have hdom : ∀ n : ℕ,
      ‖if M < n then (divCount n : ℂ) * (n : ℂ) ^ (-z) else 0‖ ≤
        (divCount n : ℝ) / (n : ℝ) ^ σ := fun n ↦ by
    split_ifs with hMn
    · have hn1 : 1 ≤ n := by omega
      rw [norm_mul, Complex.norm_natCast, norm_nat_cpow_eq hn1, Complex.neg_re,
        div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg n)]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hn1) (by linarith))
        (Nat.cast_nonneg _)
    · rw [norm_zero]; positivity
  have hsum_t : Summable (fun n : ℕ ↦
      ‖if M < n then (divCount n : ℂ) * (n : ℂ) ^ (-z) else 0‖) :=
    hsn.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom
  exact (norm_tsum_le_tsum_norm hsum_t).trans (hsum_t.tsum_le_tsum hdom hsn)

private lemma integral_norm_dirichletSum_sq_le_of_nonneg (N : ℕ) (a : ℕ → ℂ)
    {T : ℝ} (hT : 0 ≤ T) :
    ∫ t in (-T)..T, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)‖ ^ 2 ≤
      10 * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by
  by_cases hT1 : 1 ≤ T
  · exact _root_.FourthMomentRZ.integral_norm_dirichletSum_sq_le N a hT1
  have hT_lt : T < 1 := lt_of_not_ge hT1
  set S : ℝ → ℂ := fun t ↦ ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(t : ℂ) * I)
  have hpt : ∀ t : ℝ, ‖S t‖ ^ 2 ≤ (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := fun t ↦ by
    have hnorm : ‖S t‖ ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ :=
      (norm_sum_le _ _).trans <| sum_le_sum fun n hn ↦ by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have h1 : ‖(n : ℂ) ^ (-(t : ℂ) * I)‖ = 1 := by
          rw [norm_nat_cpow_eq hn1]
          simp [Real.rpow_zero]
        rw [norm_mul, h1, mul_one]
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hcs := sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 N) (fun _ ↦ (1 : ℝ)) (fun n ↦ ‖a n‖)
    simp only [one_mul, one_pow, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one] at hcs
    rw [show N + 1 - 1 = N by omega] at hcs
    exact hsq.trans hcs
  have hS_cont : Continuous S := continuous_finsetSum _ fun n hn ↦ by
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    exact continuous_const.mul ((Continuous.const_cpow (by fun_prop) (Or.inl hn_ne)))
  have hInt : IntervalIntegrable (fun t : ℝ ↦ ‖S t‖ ^ 2) volume (-T) T :=
    ((hS_cont.norm.pow 2).intervalIntegrable (-T) T)
  have hconst := intervalIntegral.integral_mono_on (by linarith) hInt
    (intervalIntegrable_const (μ := volume) (a := -T) (b := T)
      (c := (N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2))
    fun t _ ↦ hpt t
  rw [intervalIntegral.integral_const, smul_eq_mul] at hconst
  refine hconst.trans ?_
  have hcoef : (T - -T) * (N : ℝ) ≤ 10 * (T + (N : ℝ)) := by
    have h1 : T - -T = 2 * T := by ring
    rw [h1]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hsum_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
    sum_nonneg fun _ _ ↦ sq_nonneg _
  calc (T - -T) * ((N : ℝ) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2)
      = ((T - -T) * (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 := by ring
    _ ≤ 10 * (T + (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hcoef hsum_nn

lemma integral_norm_headDiv_sq_le (M : ℕ) (σ : ℝ) {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖headDiv M ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      10 * ((b - a) / 2 + (M : ℝ)) *
        ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / (n : ℝ) ^ (2 * σ) := by
  set v : ℝ := (a + b) / 2
  set T : ℝ := (b - a) / 2
  have hT : 0 ≤ T := by dsimp only [T]; linarith
  have ha_eq : a - v = -T := by dsimp only [v, T]; ring
  have hb_eq : b - v = T := by dsimp only [v, T]; ring
  have hshift :
      ∫ t in a..b, ‖headDiv M ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 =
        ∫ u in (-T)..T, ‖headDiv M ((σ : ℂ) + ((u + v : ℝ) : ℂ) * I)‖ ^ 2 := by
    have h := intervalIntegral.integral_comp_add_right
      (f := fun t : ℝ ↦ ‖headDiv M ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2) v (a := -T) (b := T)
    simpa [T, v, show -T + v = a by dsimp only [T, v]; ring,
      show T + v = b by dsimp only [T, v]; ring] using h.symm
  rw [hshift]
  set c : ℕ → ℂ := fun n ↦ (divCount n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * I))
  have hpoint : ∀ u : ℝ, ‖headDiv M ((σ : ℂ) + ((u + v : ℝ) : ℂ) * I)‖ ^ 2 =
      ‖∑ n ∈ Finset.Icc 1 M, c n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2 := fun u ↦ by
    congr 2; dsimp only [headDiv]; refine sum_congr rfl fun n hn ↦ ?_
    have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
    dsimp only [c]; rw [mul_assoc, ← Complex.cpow_add _ _ hn_ne]; congr 2; push_cast; ring
  simp_rw [hpoint]
  refine (integral_norm_dirichletSum_sq_le_of_nonneg M c hT).trans_eq ?_
  congr 1; refine sum_congr rfl fun n hn ↦ ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  dsimp only [c]
  rw [norm_mul, Complex.norm_natCast, norm_nat_cpow_eq hn1,
    show (-((σ : ℂ) + (v : ℂ) * I)).re = -σ by simp, mul_pow,
    ← Real.rpow_natCast ((n : ℝ) ^ (-σ)), ← Real.rpow_mul hn_pos.le,
    show -σ * (2 : ℕ) = -(2 * σ) by push_cast; ring, Real.rpow_neg hn_pos.le, div_eq_mul_inv]

private lemma tsum_cube_mul_geometric_le {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℝ) ^ 3) * θ ^ k) ∧
      ∑' k : ℕ, ((k + 1 : ℝ) ^ 3) * θ ^ k ≤ 6 / (1 - θ) ^ 4 := by
  have hr : ‖θ‖ < 1 := by rwa [Real.norm_of_nonneg hθ0]
  have hs := (summable_choose_mul_geometric_of_norm_lt_one 3 hr).mul_left 6
  have hle : ∀ k : ℕ, ((k + 1 : ℝ) ^ 3) * θ ^ k ≤ 6 * (((k + 3).choose 3 : ℕ) * θ ^ k) := fun k ↦ by
    have e := Nat.descFactorial_eq_factorial_mul_choose (k + 3) 3
    simp [Nat.descFactorial_succ, Nat.factorial] at e
    rify at e
    have hc : ((k : ℝ) + 1) ^ 3 ≤ 6 * ((k + 3).choose 3 : ℕ) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right hc (pow_nonneg hθ0 k)]
  have hsum := hs.of_nonneg_of_le (fun _ ↦ by positivity) hle
  refine ⟨hsum, (hsum.tsum_le_tsum hle hs).trans_eq ?_⟩
  rw [tsum_mul_left, tsum_choose_mul_geometric_of_norm_lt_one 3 hr]; ring

lemma integral_norm_tailDiv_sq_le {M : ℕ} (hM : 1 ≤ M) {σ : ℝ} (hσ : 1 < σ)
    {a b : ℝ} (hab : a ≤ b) :
    ∫ t in a..b, ‖tailDiv M ((σ : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      (2240 / (1 - (2 : ℝ) ^ (-(σ - 1))) ^ 5) * ((b - a) / 2 + (M : ℝ)) *
        (1 + Real.log M) ^ 3 / (M : ℝ) ^ (2 * σ - 1) := by
  set v : ℝ := (a + b) / 2
  set T : ℝ := (b - a) / 2
  have hT : 0 ≤ T := by dsimp only [T]; linarith
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (Nat.one_le_cast.mpr hM)
  set θ : ℝ := (2 : ℝ) ^ (-(σ - 1))
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt1 : θ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have h1θ_le1 : 1 - θ ≤ 1 := by linarith
  obtain ⟨hsum_k3, hk3_le⟩ := tsum_cube_mul_geometric_le hθ_pos.le hθ_lt1
  have hsum_g0 : Summable (fun k : ℕ ↦ θ ^ k) := summable_geometric_of_lt_one hθ_pos.le hθ_lt1
  have hθ_inv : θ⁻¹ = (2 : ℝ) ^ (σ - 1) := by
    dsimp only [θ]; rw [← Real.rpow_neg (by norm_num), neg_neg]
  set f : ℝ → ℂ := fun t ↦ tailDiv M ((σ : ℂ) + (t : ℂ) * I)
  set D : ℕ → ℝ → ℂ := fun k t ↦
    ∑ n ∈ Finset.Ioc (2 ^ k * M) (2 ^ (k + 1) * M),
      (divCount n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (t : ℂ) * I))
  have hf_cont : Continuous f := by
    have heq : f = fun t : ℝ ↦
        (riemannZeta ((σ : ℂ) + (t : ℂ) * I)) ^ 2 -
          headDiv M ((σ : ℂ) + (t : ℂ) * I) := funext fun t ↦ by
      dsimp only [f]
      have hre : 1 < ((σ : ℂ) + (t : ℂ) * I).re := by simpa using hσ
      linear_combination -(riemannZeta_sq_eq_headDiv_add_tailDiv M hre)
    rw [heq]
    have hζc : Continuous (fun t : ℝ ↦ riemannZeta ((σ : ℂ) + (t : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun t ↦ by
        have hne1 : (σ : ℂ) + (t : ℂ) * I ≠ 1 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith
        exact ContinuousAt.comp (g := riemannZeta)
          (f := fun u : ℝ ↦ (σ : ℂ) + (u : ℂ) * I)
          (differentiableAt_riemannZeta hne1).continuousAt (by fun_prop)
    have hhc : Continuous (fun t : ℝ ↦ headDiv M ((σ : ℂ) + (t : ℂ) * I)) :=
      (differentiable_headDiv M).continuous.comp (by fun_prop)
    exact (hζc.pow 2).sub hhc
  have hD_cont : ∀ k : ℕ, Continuous (D k) := fun k ↦ by
    have hdiff : Differentiable ℂ (fun z : ℂ ↦
        ∑ n ∈ Finset.Ioc (2 ^ k * M) (2 ^ (k + 1) * M), (divCount n : ℂ) * (n : ℂ) ^ (-z)) :=
      fun z ↦ DifferentiableAt.fun_sum fun n hn ↦ (differentiableAt_const _).mul <|
        differentiableAt_id.neg.const_cpow (Or.inl (Nat.cast_ne_zero.mpr (by
          have := (Finset.mem_Ioc.mp hn).1; omega)))
    exact hdiff.continuous.comp (by fun_prop)
  have hDk_int : ∀ k : ℕ,
      ∫ t in a..b, ‖D k t‖ ^ 2 ≤
        20 * (T + 2 * ((2 ^ k * M : ℕ) : ℝ)) *
          (1 + Real.log (2 ^ (k + 1) * M : ℕ)) ^ 3 /
            ((2 ^ k * M : ℕ) : ℝ) ^ (2 * σ - 1) := fun k ↦ by
    set Nk : ℕ := 2 ^ k * M
    have hNk1 : 1 ≤ Nk := Nat.mul_pos (pow_pos (by norm_num) k) hM
    have hNk_pos : (0 : ℝ) < Nk := Nat.cast_pos.mpr hNk1
    have h2Nk : 2 ^ (k + 1) * M = 2 * Nk := by dsimp only [Nk]; ring
    have hshift :
        ∫ t in a..b, ‖D k t‖ ^ 2 =
          ∫ u in (-T)..T, ‖D k (u + v)‖ ^ 2 := by
      have h := intervalIntegral.integral_comp_add_right
        (f := fun t : ℝ ↦ ‖D k t‖ ^ 2) v (a := -T) (b := T)
      simpa [T, v, show -T + v = a by dsimp only [T, v]; ring,
        show T + v = b by dsimp only [T, v]; ring] using h.symm
    rw [hshift]
    set ak : ℕ → ℂ := fun n ↦
      if n ∈ Finset.Ioc Nk (2 * Nk) then
        (divCount n : ℂ) * (n : ℂ) ^ (-((σ : ℂ) + (v : ℂ) * I))
      else 0
    have hsub_Ioc : Finset.Ioc Nk (2 * Nk) ⊆ Finset.Icc 1 (2 * Nk) := fun n hn ↦ by
      have := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩
    have hDeq : ∀ u : ℝ, ‖D k (u + v)‖ ^ 2 =
        ‖∑ n ∈ Finset.Icc 1 (2 * Nk), ak n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2 := fun u ↦ by
      congr 2; dsimp only [D]; rw [h2Nk]
      rw [← sum_subset hsub_Ioc
        (fun n _ hn ↦ by simp only [ak, hn, ↓reduceIte, zero_mul])]
      refine sum_congr rfl fun n hn ↦ ?_
      have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ioc.mp hn).1; omega)
      simp only [ak, hn, ↓reduceIte]
      rw [mul_assoc, ← Complex.cpow_add _ _ hn_ne]; congr 2; push_cast; ring
    simp_rw [hDeq]
    have hmv := integral_norm_dirichletSum_sq_le_of_nonneg (2 * Nk) ak hT
    have hsum_ak : ∑ n ∈ Finset.Icc 1 (2 * Nk), ‖ak n‖ ^ 2 ≤
        2 * (1 + Real.log (2 * Nk : ℕ)) ^ 3 / (Nk : ℝ) ^ (2 * σ - 1) := by
      rw [← sum_subset hsub_Ioc
        (fun n _ hn ↦ by simp only [ak, hn, ↓reduceIte, norm_zero, sq, mul_zero])]
      calc ∑ n ∈ Finset.Ioc Nk (2 * Nk), ‖ak n‖ ^ 2
          = ∑ n ∈ Finset.Ioc Nk (2 * Nk), (divCount n : ℝ) ^ 2 / (n : ℝ) ^ (2 * σ) := by
            refine sum_congr rfl fun n hn ↦ ?_
            have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
            have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
            simp only [ak, hn, ↓reduceIte, norm_mul, Complex.norm_natCast, norm_nat_cpow_eq hn1,
              mul_pow]
            rw [show (-((σ : ℂ) + (v : ℂ) * I)).re = -σ by simp,
              ← Real.rpow_natCast ((n : ℝ) ^ (-σ)), ← Real.rpow_mul hn_pos.le,
              show -σ * (2 : ℕ) = -(2 * σ) by push_cast; ring,
              Real.rpow_neg hn_pos.le, div_eq_mul_inv]
        _ ≤ ∑ n ∈ Finset.Ioc Nk (2 * Nk), (divCount n : ℝ) ^ 2 / (Nk : ℝ) ^ (2 * σ) :=
            sum_le_sum fun n hn ↦ div_le_div_of_nonneg_left (sq_nonneg _)
              (by positivity)
              (Real.rpow_le_rpow hNk_pos.le
                (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).1.le) (by linarith))
        _ ≤ ∑ n ∈ Finset.Icc 1 (2 * Nk), (divCount n : ℝ) ^ 2 / (Nk : ℝ) ^ (2 * σ) :=
            sum_le_sum_of_subset_of_nonneg hsub_Ioc fun _ _ _ ↦ by positivity
        _ = (∑ n ∈ Finset.Icc 1 (2 * Nk), (divCount n : ℝ) ^ 2) / (Nk : ℝ) ^ (2 * σ) :=
            (sum_div _ _ _).symm
        _ ≤ ((2 * Nk : ℕ) : ℝ) * (1 + Real.log (2 * Nk : ℕ)) ^ 3 / (Nk : ℝ) ^ (2 * σ) :=
            div_le_div_of_nonneg_right (sum_divCount_sq_le (2 * Nk) (by omega)) (by positivity)
        _ = 2 * (1 + Real.log (2 * Nk : ℕ)) ^ 3 / (Nk : ℝ) ^ (2 * σ - 1) := by
            have hpow : (Nk : ℝ) ^ (2 * σ) = (Nk : ℝ) * (Nk : ℝ) ^ (2 * σ - 1) := by
              conv_lhs => rw [show (2 * σ : ℝ) = 1 + (2 * σ - 1) by ring]
              rw [Real.rpow_add hNk_pos, Real.rpow_one]
            rw [Nat.cast_mul, Nat.cast_ofNat, hpow]
            field_simp [hNk_pos.ne']
    calc ∫ u in (-T)..T, ‖∑ n ∈ Finset.Icc 1 (2 * Nk), ak n * (n : ℂ) ^ (-(u : ℂ) * I)‖ ^ 2
        ≤ 10 * (T + ((2 * Nk : ℕ) : ℝ)) * ∑ n ∈ Finset.Icc 1 (2 * Nk), ‖ak n‖ ^ 2 := hmv
      _ ≤ 10 * (T + ((2 * Nk : ℕ) : ℝ)) *
            (2 * (1 + Real.log (2 * Nk : ℕ)) ^ 3 / (Nk : ℝ) ^ (2 * σ - 1)) :=
          mul_le_mul_of_nonneg_left hsum_ak (by positivity)
      _ = 20 * (T + 2 * (Nk : ℝ)) *
            (1 + Real.log (2 ^ (k + 1) * M : ℕ)) ^ 3 / (Nk : ℝ) ^ (2 * σ - 1) := by
          rw [h2Nk, Nat.cast_mul, Nat.cast_ofNat]; ring
  have htail_bound : ∀ t : ℝ, Summable (fun k : ℕ ↦ θ⁻¹ ^ k * ‖D k t‖ ^ 2) ∧
      ‖f t‖ ^ 2 ≤ (1 - θ)⁻¹ * ∑' k : ℕ, θ⁻¹ ^ k * ‖D k t‖ ^ 2 := fun t ↦ by
    set s : ℂ := (σ : ℂ) + (t : ℂ) * I
    have hs : 1 < s.re := by simpa [s] using hσ
    have hsn := (summable_divCount_mul_cpow hs).1
    have htail_sum : Summable (fun n : ℕ ↦
        if M < n then (divCount n : ℂ) * (n : ℂ) ^ (-s) else 0) :=
      (hsn.of_norm).indicator {n : ℕ | M < n} |>.congr fun _ ↦ by
        simp only [Set.indicator, Set.mem_ofPred_eq]
    have hpart_tend : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, D k t) atTop (𝓝 (f t)) := by
      have hsum_K : ∀ K : ℕ, ∑ k ∈ Finset.range K, D k t =
          ∑ n ∈ Finset.Ioc M (2 ^ K * M), (divCount n : ℂ) * (n : ℂ) ^ (-s) := fun K ↦ by
        induction K with
        | zero => simp
        | succ k ih =>
          rw [sum_range_succ, ih]; dsimp only [D]
          have hdisj : Disjoint (Finset.Ioc M (2 ^ k * M))
              (Finset.Ioc (2 ^ k * M) (2 ^ (k + 1) * M)) :=
            Finset.disjoint_left.mpr fun n h1 h2 ↦ by
              have := (Finset.mem_Ioc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
          have hunion : Finset.Ioc M (2 ^ k * M) ∪ Finset.Ioc (2 ^ k * M) (2 ^ (k + 1) * M) =
              Finset.Ioc M (2 ^ (k + 1) * M) := by
            ext n; simp only [Finset.mem_union, Finset.mem_Ioc]
            have hle1 : M ≤ 2 ^ k * M := Nat.le_mul_of_pos_left M (by positivity)
            have hle2 : 2 ^ k * M ≤ 2 ^ (k + 1) * M :=
              Nat.mul_le_mul_right M (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k))
            omega
          rw [← sum_union hdisj, hunion]
      simp_rw [hsum_K]
      have hsub_tend : Tendsto (fun K : ℕ ↦ 2 ^ K * M + 1) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun K hK ↦ by
          have h1 : K < 2 ^ K := Nat.lt_two_pow_self
          have h2 : 2 ^ K ≤ 2 ^ K * M := Nat.le_mul_of_pos_right _ hM
          omega⟩
      refine (htail_sum.hasSum.tendsto_sum_nat.comp hsub_tend).congr fun K ↦ ?_
      dsimp only [Function.comp_apply]
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext n; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]; omega
    have hsum_rhs : Summable (fun k : ℕ ↦ θ⁻¹ ^ k * ‖D k t‖ ^ 2) := by
      have hbd_k : ∀ k : ℕ, ‖D k t‖ ≤
          ((2 ^ (k + 1) * M : ℕ) : ℝ) * (1 + Real.log (2 ^ (k + 1) * M : ℕ)) /
            ((2 ^ k * M : ℕ) : ℝ) ^ σ := fun k ↦ by
        set Nk : ℕ := 2 ^ k * M
        have hNk1 : 1 ≤ Nk := Nat.mul_pos (pow_pos (by norm_num) k) hM
        have hNk_pos : (0 : ℝ) < Nk := Nat.cast_pos.mpr hNk1
        have h2Nk : 2 ^ (k + 1) * M = 2 * Nk := by dsimp only [Nk]; ring
        refine (norm_sum_le _ _).trans ?_
        calc ∑ n ∈ Finset.Ioc Nk (2 ^ (k + 1) * M),
              ‖(divCount n : ℂ) * (n : ℂ) ^ (-s)‖
            ≤ ∑ n ∈ Finset.Ioc Nk (2 * Nk), (divCount n : ℝ) / (Nk : ℝ) ^ σ := by
              rw [h2Nk]
              refine sum_le_sum fun n hn ↦ ?_
              have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
              rw [norm_mul, Complex.norm_natCast, norm_nat_cpow_eq hn1,
                show (-s).re = -σ by simp [s], Real.rpow_neg (Nat.cast_nonneg n),
                ← div_eq_mul_inv]
              exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
                (Real.rpow_le_rpow hNk_pos.le (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).1.le)
                  (by linarith))
          _ ≤ ∑ n ∈ Finset.Icc 1 (2 * Nk), (divCount n : ℝ) / (Nk : ℝ) ^ σ :=
              sum_le_sum_of_subset_of_nonneg (fun n hn ↦ by
                have := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, this.2⟩)
                fun _ _ _ ↦ by positivity
          _ = (∑ n ∈ Finset.Icc 1 (2 * Nk), (divCount n : ℝ)) / (Nk : ℝ) ^ σ :=
              (sum_div _ _ _).symm
          _ ≤ ((2 * Nk : ℕ) : ℝ) * (1 + Real.log (2 * Nk : ℕ)) / (Nk : ℝ) ^ σ :=
              div_le_div_of_nonneg_right (sum_divCount_le (2 * Nk) (by omega)) (by positivity)
          _ = _ := by rw [h2Nk]
      have hgeom : Summable (fun k : ℕ ↦ (4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2) * θ ^ k) := by
        have h1 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2) * θ ^ k) := by
          refine summable_pow_mul_geometric_of_norm_lt_one 2 ?_
          rwa [Real.norm_of_nonneg hθ_pos.le]
        have h2 : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 1) * θ ^ k) := by
          refine summable_pow_mul_geometric_of_norm_lt_one 1 ?_
          rwa [Real.norm_of_nonneg hθ_pos.le]
        exact (((h1.mul_left 4).add (h2.mul_left (8 * (2 + Real.log M)))).add
          (hsum_g0.mul_left (4 * (2 + Real.log M) ^ 2))).congr fun k ↦ by ring
      refine hgeom.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
      have hNk_pos : (0 : ℝ) < (2 ^ k * M : ℕ) := Nat.cast_pos.mpr (Nat.mul_pos (by positivity) hM)
      have hlg : 1 + Real.log (2 ^ (k + 1) * M : ℕ) ≤ 1 + Real.log M + (k + 1 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          Real.log_mul (by positivity) hMpos.ne', Real.log_pow, Nat.cast_add, Nat.cast_one]
        have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have hbd1 : ‖D k t‖ ≤ 2 * (1 + Real.log M + (k + 1 : ℝ)) /
          ((2 ^ k * M : ℕ) : ℝ) ^ (σ - 1) := by
        have h2eq : ((2 ^ (k + 1) * M : ℕ) : ℝ) = 2 * ((2 ^ k * M : ℕ) : ℝ) := by
          push_cast; ring
        have hpow_s : ((2 ^ k * M : ℕ) : ℝ) ^ σ =
            ((2 ^ k * M : ℕ) : ℝ) * ((2 ^ k * M : ℕ) : ℝ) ^ (σ - 1) := by
          conv_lhs => rw [show σ = 1 + (σ - 1) by ring]
          rw [Real.rpow_add hNk_pos, Real.rpow_one]
        calc ‖D k t‖
            ≤ ((2 ^ (k + 1) * M : ℕ) : ℝ) * (1 + Real.log (2 ^ (k + 1) * M : ℕ)) /
                ((2 ^ k * M : ℕ) : ℝ) ^ σ := hbd_k k
          _ ≤ ((2 ^ (k + 1) * M : ℕ) : ℝ) * (1 + Real.log M + (k + 1 : ℝ)) /
                ((2 ^ k * M : ℕ) : ℝ) ^ σ :=
              div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hlg (Nat.cast_nonneg _)) (by positivity)
          _ = 2 * (1 + Real.log M + (k + 1 : ℝ)) / ((2 ^ k * M : ℕ) : ℝ) ^ (σ - 1) := by
              rw [h2eq, hpow_s]
              field_simp [hNk_pos.ne', (Real.rpow_pos_of_pos hNk_pos (σ - 1)).ne']
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hbd1 2
      have hden_ge : ((2 : ℝ) ^ (σ - 1)) ^ (2 * k) ≤
          (((2 ^ k * M : ℕ) : ℝ) ^ (σ - 1)) ^ 2 := by
        have hpow_eq : (((2 ^ k * M : ℕ) : ℝ) ^ (σ - 1)) ^ 2 =
            ((2 : ℝ) ^ (σ - 1)) ^ (2 * k) * ((M : ℝ) ^ (σ - 1)) ^ 2 := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
            Real.mul_rpow (by positivity) (by positivity), mul_pow,
            ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
            show (k : ℝ) * (σ - 1) * (2 : ℕ) = (σ - 1) * ((2 * k : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_mul (by norm_num), Real.rpow_natCast]
        rw [hpow_eq]
        have hM1_rpow : 1 ≤ ((M : ℝ) ^ (σ - 1)) ^ 2 :=
          one_le_pow₀ (Real.one_le_rpow (Nat.one_le_cast.mpr hM) (by linarith))
        exact le_mul_of_one_le_right (by positivity) hM1_rpow
      have hsq_D : ‖D k t‖ ^ 2 ≤
          4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2 / ((2 : ℝ) ^ (σ - 1)) ^ (2 * k) := by
        rw [div_pow, mul_pow] at hsq1
        refine (hsq1.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
          hden_ge)).trans_eq (by ring)
      calc θ⁻¹ ^ k * ‖D k t‖ ^ 2
          ≤ θ⁻¹ ^ k * (4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2 / ((2 : ℝ) ^ (σ - 1)) ^ (2 * k)) :=
            mul_le_mul_of_nonneg_left hsq_D (by positivity)
        _ = 4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2 * θ ^ k := by
            have h2s_ne : ((2 : ℝ) ^ (σ - 1)) ^ k ≠ 0 := by positivity
            rw [hθ_inv]
            calc ((2 : ℝ) ^ (σ - 1)) ^ k *
                  (4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2 / ((2 : ℝ) ^ (σ - 1)) ^ (2 * k))
                = ((2 : ℝ) ^ (σ - 1)) ^ k * (4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2) /
                    (((2 : ℝ) ^ (σ - 1)) ^ k * ((2 : ℝ) ^ (σ - 1)) ^ k) := by
                  rw [mul_div_assoc', ← pow_add, show k + k = 2 * k by ring]
              _ = 4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2 * (((2 : ℝ) ^ (σ - 1))⁻¹) ^ k := by
                  rw [inv_pow]; field_simp [h2s_ne]
              _ = 4 * (1 + Real.log M + (k + 1 : ℝ)) ^ 2 * θ ^ k := by
                  dsimp only [θ]; rw [← Real.rpow_neg (by norm_num)]
    have hK_le : ∀ K : ℕ, ‖∑ k ∈ Finset.range K, D k t‖ ^ 2 ≤
        (1 - θ)⁻¹ * ∑' k : ℕ, θ⁻¹ ^ k * ‖D k t‖ ^ 2 := fun K ↦ by
      have hcs := sum_mul_sq_le_sq_mul_sq (Finset.range K)
        (fun k ↦ (θ ^ k) ^ (1 / 2 : ℝ))
        (fun k ↦ (θ⁻¹ ^ k) ^ (1 / 2 : ℝ) * ‖D k t‖)
      have hprod1 : ∀ k : ℕ,
          (θ ^ k) ^ (1 / 2 : ℝ) * ((θ⁻¹ ^ k) ^ (1 / 2 : ℝ) * ‖D k t‖) = ‖D k t‖ := fun k ↦ by
        rw [← mul_assoc, ← Real.mul_rpow (by positivity) (by positivity), ← mul_pow,
          mul_inv_cancel₀ hθ_pos.ne', one_pow, Real.one_rpow, one_mul]
      have hsq1 : ∀ k : ℕ, ((θ ^ k) ^ (1 / 2 : ℝ)) ^ 2 = θ ^ k := fun k ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      have hsq2 : ∀ k : ℕ, ((θ⁻¹ ^ k) ^ (1 / 2 : ℝ) * ‖D k t‖) ^ 2 = θ⁻¹ ^ k * ‖D k t‖ ^ 2 :=
        fun k ↦ by rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
      simp_rw [hprod1, hsq1, hsq2] at hcs
      have hgeomθ : ∑ k ∈ Finset.range K, θ ^ k ≤ (1 - θ)⁻¹ := by
        have h := hsum_g0.sum_le_tsum (Finset.range K) fun _ _ ↦ by positivity
        rwa [tsum_geometric_of_lt_one hθ_pos.le hθ_lt1] at h
      have htail2 : ∑ k ∈ Finset.range K, θ⁻¹ ^ k * ‖D k t‖ ^ 2 ≤
          ∑' k : ℕ, θ⁻¹ ^ k * ‖D k t‖ ^ 2 :=
        hsum_rhs.sum_le_tsum _ fun _ _ ↦ by positivity
      calc ‖∑ k ∈ Finset.range K, D k t‖ ^ 2
          ≤ (∑ k ∈ Finset.range K, ‖D k t‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        _ ≤ (∑ k ∈ Finset.range K, θ ^ k) *
              (∑ k ∈ Finset.range K, θ⁻¹ ^ k * ‖D k t‖ ^ 2) := hcs
        _ ≤ (1 - θ)⁻¹ * ∑' k : ℕ, θ⁻¹ ^ k * ‖D k t‖ ^ 2 :=
            mul_le_mul hgeomθ htail2 (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    exact ⟨hsum_rhs, le_of_tendsto ((hpart_tend.norm).pow 2) (Eventually.of_forall hK_le)⟩
  set A_coeff : ℝ := 320 * (T + (M : ℝ)) / (M : ℝ) ^ (2 * σ - 1)
  have hA_nn : 0 ≤ A_coeff := by positivity
  have hsum_dom : Summable (fun k : ℕ ↦
      A_coeff * ((1 + Real.log M) ^ 3 * θ ^ k + ((k + 1 : ℝ) ^ 3) * θ ^ k)) :=
    ((hsum_g0.mul_left ((1 + Real.log M) ^ 3)).add hsum_k3).mul_left A_coeff
  have hterm_int_le : ∀ k : ℕ,
      ∫ t in Set.Ioc a b, ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖ ≤
        A_coeff * ((1 + Real.log M) ^ 3 * θ ^ k + ((k + 1 : ℝ) ^ 3) * θ ^ k) := fun k ↦ by
    have hnn : ∀ t : ℝ, ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖ = θ⁻¹ ^ k * ‖D k t‖ ^ 2 :=
      fun _ ↦ Real.norm_of_nonneg (by positivity)
    simp_rw [hnn, integral_const_mul, ← intervalIntegral.integral_of_le hab]
    have hlg3 : (1 + Real.log (2 ^ (k + 1) * M : ℕ)) ^ 3 ≤
        8 * ((1 + Real.log M) ^ 3 + (k + 1 : ℝ) ^ 3) := by
      have hlg : 1 + Real.log (2 ^ (k + 1) * M : ℕ) ≤ (1 + Real.log M) + (k + 1 : ℝ) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          Real.log_mul (by positivity) hMpos.ne', Real.log_pow, Nat.cast_add, Nat.cast_one]
        have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
        nlinarith [Nat.cast_nonneg (α := ℝ) k]
      have ha : 0 ≤ 1 + Real.log M := by linarith
      have hb : 0 ≤ (k + 1 : ℝ) := by positivity
      have hcub : ((1 + Real.log M) + (k + 1 : ℝ)) ^ 3 ≤
          8 * ((1 + Real.log M) ^ 3 + (k + 1 : ℝ) ^ 3) := by
        nlinarith [mul_nonneg (sq_nonneg ((1 + Real.log M) - (k + 1 : ℝ))) (add_nonneg ha hb),
          pow_nonneg ha 3, pow_nonneg hb 3]
      exact (pow_le_pow_left₀ (by positivity) hlg 3).trans hcub
    have hT_bd : T + 2 * ((2 ^ k * M : ℕ) : ℝ) ≤ 2 * (2 : ℝ) ^ k * (T + (M : ℝ)) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
      nlinarith
    have hratio : θ⁻¹ ^ k * (2 * (2 : ℝ) ^ k) / ((2 ^ k * M : ℕ) : ℝ) ^ (2 * σ - 1) =
        2 * θ ^ k / (M : ℝ) ^ (2 * σ - 1) := by
      have hpow_Nk : ((2 ^ k * M : ℕ) : ℝ) ^ (2 * σ - 1) =
          (2 : ℝ) ^ ((k : ℝ) * (2 * σ - 1)) * (M : ℝ) ^ (2 * σ - 1) := by
        rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          Real.mul_rpow (by positivity) hMpos.le,
          ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num)]
      have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ (k : ℝ) := (Real.rpow_natCast 2 k).symm
      have hθinv_k : θ⁻¹ ^ k = (2 : ℝ) ^ ((k : ℝ) * (σ - 1)) := by
        rw [hθ_inv, ← Real.rpow_natCast ((2 : ℝ) ^ (σ - 1)) k,
          ← Real.rpow_mul (by norm_num), mul_comm]
      have hθ_k : θ ^ k = (2 : ℝ) ^ (-((k : ℝ) * (σ - 1))) := by
        dsimp only [θ]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(σ - 1))) k, ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      rw [hpow_Nk, h2k, hθinv_k, hθ_k]
      have hcombine : (2 : ℝ) ^ ((k : ℝ) * (σ - 1)) * (2 : ℝ) ^ (k : ℝ) /
          (2 : ℝ) ^ ((k : ℝ) * (2 * σ - 1)) = (2 : ℝ) ^ (-((k : ℝ) * (σ - 1))) := by
        rw [← Real.rpow_add (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; ring
      calc (2 : ℝ) ^ ((k : ℝ) * (σ - 1)) * (2 * (2 : ℝ) ^ (k : ℝ)) /
            ((2 : ℝ) ^ ((k : ℝ) * (2 * σ - 1)) * (M : ℝ) ^ (2 * σ - 1))
          = 2 * ((2 : ℝ) ^ ((k : ℝ) * (σ - 1)) * (2 : ℝ) ^ (k : ℝ) /
              (2 : ℝ) ^ ((k : ℝ) * (2 * σ - 1))) / (M : ℝ) ^ (2 * σ - 1) := by ring
        _ = 2 * (2 : ℝ) ^ (-((k : ℝ) * (σ - 1))) / (M : ℝ) ^ (2 * σ - 1) := by rw [hcombine]
    calc θ⁻¹ ^ k * ∫ t in a..b, ‖D k t‖ ^ 2
        ≤ θ⁻¹ ^ k * (20 * (T + 2 * ((2 ^ k * M : ℕ) : ℝ)) *
            (1 + Real.log (2 ^ (k + 1) * M : ℕ)) ^ 3 /
              ((2 ^ k * M : ℕ) : ℝ) ^ (2 * σ - 1)) :=
          mul_le_mul_of_nonneg_left (hDk_int k) (by positivity)
      _ ≤ θ⁻¹ ^ k * (20 * (2 * (2 : ℝ) ^ k * (T + (M : ℝ))) *
            (8 * ((1 + Real.log M) ^ 3 + (k + 1 : ℝ) ^ 3)) /
              ((2 ^ k * M : ℕ) : ℝ) ^ (2 * σ - 1)) := by gcongr
      _ = (θ⁻¹ ^ k * (2 * (2 : ℝ) ^ k) / ((2 ^ k * M : ℕ) : ℝ) ^ (2 * σ - 1)) *
            (160 * (T + (M : ℝ)) * ((1 + Real.log M) ^ 3 + (k + 1 : ℝ) ^ 3)) := by ring
      _ = (2 * θ ^ k / (M : ℝ) ^ (2 * σ - 1)) *
            (160 * (T + (M : ℝ)) * ((1 + Real.log M) ^ 3 + (k + 1 : ℝ) ^ 3)) := by rw [hratio]
      _ = A_coeff * ((1 + Real.log M) ^ 3 * θ ^ k + ((k + 1 : ℝ) ^ 3) * θ ^ k) := by
          dsimp only [A_coeff]; ring
  have hsum_int_D : Summable (fun k : ℕ ↦
      ∫ t in Set.Ioc a b, ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖) :=
    hsum_dom.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hterm_int_le
  have hD_intOn : ∀ k : ℕ, IntegrableOn (fun t : ℝ ↦ θ⁻¹ ^ k * ‖D k t‖ ^ 2)
      (Set.Ioc a b) := fun k ↦
    ((continuous_const.mul ((continuous_pow 2).comp (hD_cont k).norm)).continuousOn.integrableOn_Icc
      ).mono_set Set.Ioc_subset_Icc_self
  have hf_intOn : IntegrableOn (fun t : ℝ ↦ ‖f t‖ ^ 2) (Set.Ioc a b) :=
    (((continuous_pow 2).comp hf_cont.norm).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have h1le : (1 : ℝ) ≤ (1 + Real.log M) ^ 3 := one_le_pow₀ (by linarith)
  have hstep_lint : ∫ t in Set.Ioc a b, ‖f t‖ ^ 2 ≤
      (1 - θ)⁻¹ * ∑' k : ℕ, ∫ t in Set.Ioc a b, ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖ := by
    have hsum3 : Summable
        (fun k : ℕ ↦ (1 - θ)⁻¹ * ∫ t in Set.Ioc a b, ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖) :=
      hsum_int_D.mul_left (1 - θ)⁻¹
    rw [← tsum_mul_left, ← ENNReal.ofReal_le_ofReal_iff (tsum_nonneg fun _ ↦
      mul_nonneg (inv_nonneg.mpr h1θ_pos.le) (integral_nonneg fun _ ↦ norm_nonneg _)),
      ofReal_integral_eq_lintegral_ofReal hf_intOn (Eventually.of_forall fun _ ↦ sq_nonneg _),
      ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ mul_nonneg (inv_nonneg.mpr h1θ_pos.le)
        (integral_nonneg fun _ ↦ norm_nonneg _)) hsum3]
    have hlhs_le : ∫⁻ t in Set.Ioc a b, ENNReal.ofReal (‖f t‖ ^ 2) ≤
        ∫⁻ t in Set.Ioc a b, ∑' k : ℕ,
          ENNReal.ofReal ((1 - θ)⁻¹ * (θ⁻¹ ^ k * ‖D k t‖ ^ 2)) := by
      refine lintegral_mono fun t ↦ ?_
      have hterm_nn : ∀ k : ℕ, 0 ≤ (1 - θ)⁻¹ * (θ⁻¹ ^ k * ‖D k t‖ ^ 2) := fun _ ↦ by positivity
      rw [← ENNReal.ofReal_tsum_of_nonneg hterm_nn ((htail_bound t).1.mul_left _), tsum_mul_left]
      exact ENNReal.ofReal_le_ofReal (htail_bound t).2
    refine hlhs_le.trans_eq ?_
    have hmeas_k : ∀ k : ℕ, AEMeasurable
        (fun t : ℝ ↦ ENNReal.ofReal ((1 - θ)⁻¹ * (θ⁻¹ ^ k * ‖D k t‖ ^ 2)))
        (volume.restrict (Set.Ioc a b)) := fun k ↦
      (ENNReal.continuous_ofReal.comp
        (continuous_const.mul
          (continuous_const.mul ((hD_cont k).norm.pow 2)))).measurable.aemeasurable
    rw [lintegral_tsum hmeas_k]
    refine tsum_congr fun k ↦ ?_
    have heq_k : ∀ t : ℝ, (1 - θ)⁻¹ * (θ⁻¹ ^ k * ‖D k t‖ ^ 2) =
        (1 - θ)⁻¹ * ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖ := fun _ ↦ by
      rw [Real.norm_of_nonneg (by positivity)]
    simp_rw [heq_k]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hD_intOn k).norm.const_mul (1 - θ)⁻¹)
      (Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr h1θ_pos.le) (norm_nonneg _)),
      integral_const_mul]
  rw [intervalIntegral.integral_of_le hab]
  have h1θ_pow : (1 - θ) ^ 4 ≤ (1 - θ) := by
    calc (1 - θ) ^ 4 = (1 - θ) * (1 - θ) ^ 3 := by ring
      _ ≤ (1 - θ) * 1 ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1θ_pos.le h1θ_le1 3) h1θ_pos.le
      _ = 1 - θ := by ring
  calc ∫ t in Set.Ioc a b, ‖f t‖ ^ 2
      ≤ (1 - θ)⁻¹ * ∑' k : ℕ, ∫ t in Set.Ioc a b, ‖θ⁻¹ ^ k * ‖D k t‖ ^ 2‖ := hstep_lint
    _ ≤ (1 - θ)⁻¹ * ∑' k : ℕ,
          A_coeff * ((1 + Real.log M) ^ 3 * θ ^ k + ((k + 1 : ℝ) ^ 3) * θ ^ k) :=
        mul_le_mul_of_nonneg_left (hsum_int_D.tsum_le_tsum hterm_int_le hsum_dom)
          (inv_nonneg.mpr h1θ_pos.le)
    _ = (1 - θ)⁻¹ * (A_coeff * ((1 + Real.log M) ^ 3 / (1 - θ) +
          ∑' k : ℕ, ((k + 1 : ℝ) ^ 3) * θ ^ k)) := by
        rw [tsum_mul_left, Summable.tsum_add (hsum_g0.mul_left _) hsum_k3, tsum_mul_left,
          tsum_geometric_of_lt_one hθ_pos.le hθ_lt1, div_eq_mul_inv]
    _ ≤ (1 - θ)⁻¹ * (A_coeff * ((1 + Real.log M) ^ 3 / (1 - θ) + 6 / (1 - θ) ^ 4)) := by
        gcongr
    _ ≤ (1 - θ)⁻¹ * (A_coeff * (7 * (1 + Real.log M) ^ 3 / (1 - θ) ^ 4)) := by
        have hterm1 : (1 + Real.log M) ^ 3 / (1 - θ) ≤ (1 + Real.log M) ^ 3 / (1 - θ) ^ 4 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos h1θ_pos 4) h1θ_pow
        have hterm2 : 6 / (1 - θ) ^ 4 ≤ 6 * (1 + Real.log M) ^ 3 / (1 - θ) ^ 4 :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
        have hcomb : (1 + Real.log M) ^ 3 / (1 - θ) + 6 / (1 - θ) ^ 4 ≤
            7 * (1 + Real.log M) ^ 3 / (1 - θ) ^ 4 := by
          calc (1 + Real.log M) ^ 3 / (1 - θ) + 6 / (1 - θ) ^ 4
              ≤ (1 + Real.log M) ^ 3 / (1 - θ) ^ 4 + 6 * (1 + Real.log M) ^ 3 / (1 - θ) ^ 4 :=
                add_le_add hterm1 hterm2
            _ = 7 * (1 + Real.log M) ^ 3 / (1 - θ) ^ 4 := by ring
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcomb hA_nn)
          (inv_nonneg.mpr h1θ_pos.le)
    _ = (2240 / (1 - θ) ^ 5) * (T + (M : ℝ)) * (1 + Real.log M) ^ 3 / (M : ℝ) ^ (2 * σ - 1) := by
        dsimp only [A_coeff]
        rw [show (1 - θ) ^ 5 = (1 - θ) * (1 - θ) ^ 4 by ring]
        field_simp [h1θ_pos.ne', (Real.rpow_pos_of_pos hMpos (2 * σ - 1)).ne']
        ring

noncomputable def chiFactor (z : ℂ) : ℂ :=
  (2 : ℂ) * (2 * (π : ℂ)) ^ (-(1 - z)) * Complex.Gamma (1 - z) *
    Complex.cos ((π : ℂ) * (1 - z) / 2)

lemma differentiableOn_chiFactor :
    DifferentiableOn ℂ chiFactor {z : ℂ | z.re < 1} := fun z hz ↦ by
  have hz' : z.re < 1 := hz
  have h1z_pos : 0 < (1 - z).re := by simp [hz']
  have h2pi : (2 * (π : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have hsub : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w) z :=
    (differentiableAt_const 1).sub differentiableAt_id
  have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (2 * (π : ℂ)) ^ (-(1 - w))) z :=
    hsub.neg.const_cpow (Or.inl h2pi)
  have hG : DifferentiableAt ℂ Complex.Gamma (1 - z) :=
    Complex.differentiableAt_Gamma _ fun m hm ↦ by
      have hre := congrArg Complex.re hm
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) m]
  have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.Gamma (1 - w)) z :=
    DifferentiableAt.comp (f := fun w : ℂ ↦ 1 - w) (g := Complex.Gamma) z hG hsub
  have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ Complex.cos ((π : ℂ) * (1 - w) / 2)) z :=
    Complex.differentiable_cos.differentiableAt.comp z
      (((differentiableAt_const _).mul hsub).div_const 2)
  exact (((differentiableAt_const 2).mul h1).mul h2 |>.mul h3).differentiableWithinAt

lemma riemannZeta_eq_chiFactor_mul {z : ℂ} (hz : z.re < 1) (hz0 : z ≠ 0) :
    riemannZeta z = chiFactor z * riemannZeta (1 - z) := by
  have h1z_pos : 0 < (1 - z).re := by simp [hz]
  have hnot_neg : ∀ n : ℕ, 1 - z ≠ -(n : ℂ) := fun n h ↦ by
    have := congrArg Complex.re h
    simp only [Complex.neg_re, Complex.natCast_re] at this
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hne1 : 1 - z ≠ 1 := fun h ↦ hz0 (by linear_combination -h)
  have hfe := riemannZeta_one_sub hnot_neg hne1
  rw [show 1 - (1 - z) = z by ring] at hfe
  exact hfe

lemma exists_norm_chiFactor_le_on_strip {a b : ℝ} (hb : b ≤ 3 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖chiFactor z‖ ≤ C * (1 + |z.im|) ^ (1 / 2 - z.re) := by
  obtain ⟨c₂, hc₂, hst⟩ :=
    _root_.FourthMomentRZ.exists_norm_Gamma_le_on_strip (B := max (1 / 4) (1 - a)) (le_max_left _ _)
  refine ⟨2 * c₂, by positivity, fun z hz_lo hz_hi ↦ ?_⟩
  set w : ℂ := 1 - z
  have hw_lo : (1 / 4 : ℝ) ≤ w.re := by simp [w]; linarith
  have hw_hi : w.re ≤ max (1 / 4) (1 - a) := by
    simp only [w, Complex.sub_re, Complex.one_re]
    exact le_trans (by linarith) (le_max_right _ _)
  have hw_im : |w.im| = |z.im| := by simp [w]
  have hGamma := hst w hw_lo hw_hi
  rw [hw_im, show w.re - 1 / 2 = 1 / 2 - z.re by simp [w]; ring] at hGamma
  have h2pi : ‖(2 * (π : ℂ)) ^ (-w)‖ ≤ 1 := by
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, Complex.neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
  have hcos : ‖Complex.cos ((π : ℂ) * w / 2)‖ ≤ rexp (π * |z.im| / 2) := by
    rw [Complex.cos]
    have him1 : ((π : ℂ) * w / 2 * I).re = -(π * w.im / 2) := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    have him2 : (-((π : ℂ) * w / 2) * I).re = π * w.im / 2 := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    rw [norm_div, Complex.norm_ofNat]
    have h1 := norm_add_le (cexp ((π : ℂ) * w / 2 * I))
      (cexp (-((π : ℂ) * w / 2) * I))
    rw [Complex.norm_exp, Complex.norm_exp, him1, him2] at h1
    have he1 : rexp (-(π * w.im / 2)) ≤ rexp (π * |z.im| / 2) :=
      Real.exp_le_exp.mpr (by rw [← hw_im]; nlinarith [neg_abs_le w.im, Real.pi_pos])
    have he2 : rexp (π * w.im / 2) ≤ rexp (π * |z.im| / 2) :=
      Real.exp_le_exp.mpr (by rw [← hw_im]; nlinarith [le_abs_self w.im, Real.pi_pos])
    linarith
  dsimp only [chiFactor]
  change ‖(2 : ℂ) * (2 * (π : ℂ)) ^ (-w) * Complex.Gamma w *
    Complex.cos ((π : ℂ) * w / 2)‖ ≤ _
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖(2 * (π : ℂ)) ^ (-w)‖ * ‖Complex.Gamma w‖ * ‖Complex.cos ((π : ℂ) * w / 2)‖
      ≤ 2 * 1 * (c₂ * (1 + |z.im|) ^ (1 / 2 - z.re) * rexp (-π * |z.im| / 2)) *
          rexp (π * |z.im| / 2) := by gcongr
    _ = 2 * c₂ * (1 + |z.im|) ^ (1 / 2 - z.re) *
          (rexp (-π * |z.im| / 2) * rexp (π * |z.im| / 2)) := by ring
    _ = 2 * c₂ * (1 + |z.im|) ^ (1 / 2 - z.re) := by
          rw [← Real.exp_add, show -π * |z.im| / 2 + π * |z.im| / 2 = 0 by ring,
            Real.exp_zero, mul_one]

lemma exists_norm_chiFactor_le :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ C * (1 + |z.im|) ^ (1 / 2 - z.re) :=
  exists_norm_chiFactor_le_on_strip (a := -(1 / 2)) (b := 3 / 4) le_rfl
end PaperLib.RiemannZeta

namespace FourthMomentRZ
open PaperLib.RiemannZeta

lemma integrable_rpow_mul_exp_neg_sq (B : ℝ) :
    Integrable (fun y : ℝ ↦ (1 + |y|) ^ B * rexp (-(y ^ 2))) := by
  set k : ℕ := ⌈B⌉₊
  have hdom : ∀ y : ℝ, (1 + |y|) ^ B * rexp (-(y ^ 2)) ≤
      (k.factorial : ℝ) * rexp 2 * rexp (-(1 / 2) * y ^ 2) := fun y ↦ by
    have h1 : (1 + |y|) ^ B ≤ (1 + |y|) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg y]) (Nat.le_ceil B)
    have h2 : (1 + |y|) ^ k ≤ (k.factorial : ℝ) * rexp (1 + |y|) :=
      ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
        (Real.pow_div_factorial_le_exp (1 + |y|) (by positivity) k)).trans_eq (mul_comm _ _)
    have hq : 1 + |y| + -(y ^ 2) ≤ 2 + -(1 / 2) * y ^ 2 := by
      have hy2 : |y| ^ 2 = y ^ 2 := sq_abs y
      nlinarith [sq_nonneg (|y| - 1)]
    calc (1 + |y|) ^ B * rexp (-(y ^ 2))
        ≤ (k.factorial : ℝ) * rexp (1 + |y|) * rexp (-(y ^ 2)) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
      _ = (k.factorial : ℝ) * rexp (1 + |y| + -(y ^ 2)) := by rw [mul_assoc, ← Real.exp_add]
      _ ≤ (k.factorial : ℝ) * rexp (2 + -(1 / 2) * y ^ 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hq) (by positivity)
      _ = (k.factorial : ℝ) * rexp 2 * rexp (-(1 / 2) * y ^ 2) := by
          rw [Real.exp_add, mul_assoc]
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul
    ((k.factorial : ℝ) * rexp 2)).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
  · refine Continuous.aestronglyMeasurable (Continuous.mul ?_ (by fun_prop))
    exact Continuous.rpow_const (by fun_prop) fun y ↦ Or.inl (by linarith [abs_nonneg y])
  · rw [Real.norm_of_nonneg (by positivity)]; exact hdom y

-- Contour shift for the approximate functional equation.
private lemma vertical_shift_simple_pole {H : ℂ → ℂ} {a b C B : ℝ}
    (ha : a < 0) (hb : 0 < b) (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hdiff : DifferentiableOn ℂ H {w : ℂ | a - 1 / 8 < w.re ∧ w.re < b + 1 / 8})
    (hbound : ∀ x y : ℝ, a ≤ x → x ≤ b → 1 ≤ |y| →
      ‖H ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * (1 + |y|) ^ B * rexp (-(y ^ 2))) :
    (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I)) =
      H 0 := by
  set F : ℂ → ℂ := fun w ↦ H w / w
  set U0 : Set ℂ := {w : ℂ | a - 1 / 8 < w.re ∧ w.re < b + 1 / 8}
  have hU0_open : IsOpen U0 :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have h0U0 : (0 : ℂ) ∈ U0 := by simp [U0]; constructor <;> linarith
  set R : ℂ → ℂ := fun w ↦ if w = 0 then dslope H 0 0 else F w - H 0 * w⁻¹
  have hR_diff : DifferentiableOn ℂ R U0 := fun w hw ↦ by
    by_cases hw0 : w = 0
    · subst hw0
      have hd := ((Complex.differentiableOn_dslope (hU0_open.mem_nhds h0U0)).mpr
        hdiff).differentiableAt (hU0_open.mem_nhds h0U0)
      refine (hd.congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hU0_open.mem_nhds h0U0] with z _
      by_cases hz0 : z = 0
      · subst hz0; simp [R]
      · dsimp only [R, F]; simp only [hz0, ↓reduceIte]
        rw [dslope_of_ne _ hz0, slope_def_field, sub_zero]; field_simp [hz0]
    · have hopen : IsOpen (U0 ∩ ({0}ᶜ : Set ℂ)) :=
        hU0_open.inter isClosed_singleton.isOpen_compl
      have hmem : w ∈ U0 ∩ ({0}ᶜ : Set ℂ) := ⟨hw, hw0⟩
      have hHd : DifferentiableAt ℂ H w := (hdiff w hw).differentiableAt (hU0_open.mem_nhds hw)
      have hFd : DifferentiableAt ℂ F w := hHd.div differentiableAt_id hw0
      have hPd : DifferentiableAt ℂ (fun z : ℂ ↦ H 0 * z⁻¹) w :=
        (differentiableAt_const _).mul (differentiableAt_id.inv hw0)
      refine ((hFd.sub hPd).congr_of_eventuallyEq ?_).differentiableWithinAt
      filter_upwards [hopen.mem_nhds hmem] with z hz
      have hz0 : z ≠ 0 := hz.2
      dsimp only [R]; simp only [hz0, ↓reduceIte]; rfl
  have hrect_U : ∀ U : ℝ, 1 ≤ U → rectInt F a b (-U) U = 2 * (π : ℂ) * I * H 0 := fun U hU ↦ by
    have hsub : Set.Icc a b ×ℂ Set.Icc (-U) U ⊆ U0 := fun z hz ↦ by
      rcases Complex.mem_reProdIm.mp hz with ⟨hre, _⟩
      exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
    have hcongr : rectInt F a b (-U) U =
        rectInt (fun z ↦ R z + H 0 * (z - 0)⁻¹) a b (-U) U := by
      refine rectInt_congr (fun x _ ↦ ?_) (fun x _ ↦ ?_) (fun y _ ↦ ?_) (fun y _ ↦ ?_)
      · have hne : (x : ℂ) + ((-U : ℝ) : ℂ) * I ≠ 0 := fun h ↦ by
          have := congrArg Complex.im h; simp at this; linarith
        dsimp only [R]; simp only [hne, ↓reduceIte, sub_zero]; ring
      · have hne : (x : ℂ) + (U : ℂ) * I ≠ 0 := fun h ↦ by
          have := congrArg Complex.im h; simp at this; linarith
        dsimp only [R]; simp only [hne, ↓reduceIte, sub_zero]; ring
      · have hne : (b : ℂ) + (y : ℂ) * I ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith
        dsimp only [R]; simp only [hne, ↓reduceIte, sub_zero]; ring
      · have hne : (a : ℂ) + (y : ℂ) * I ≠ 0 := fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith
        dsimp only [R]; simp only [hne, ↓reduceIte, sub_zero]; ring
    have hc_inv : ContinuousOn (fun z : ℂ ↦ H 0 * (z - 0)⁻¹)
        (Set.uIcc a b ×ℂ {-U, U} ∪ {a, b} ×ℂ Set.uIcc (-U) U) :=
      continuousOn_const.mul (continuousOn_rectEdges_inv_sub (p := (0 : ℂ)) (a := a) (b := b)
        (c := -U) (d := U) (by simp [ha.ne']) (by simp [hb.ne])
        (by intro h; simp at h; linarith) (by intro h; simp at h; linarith))
    have hR_cont : ContinuousOn R (Set.uIcc a b ×ℂ {-U, U} ∪ {a, b} ×ℂ Set.uIcc (-U) U) := by
      refine (hR_diff.continuousOn).mono fun z hz ↦ ?_
      rw [Set.uIcc_of_le (by linarith : a ≤ b), Set.uIcc_of_le (by linarith : -U ≤ U)] at hz
      rcases hz with h | h
      · have hre := (Complex.mem_reProdIm.mp h).1; exact ⟨by linarith [hre.1], by linarith [hre.2]⟩
      · have hre := (Complex.mem_reProdIm.mp h).1
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hre
        rcases hre with h1 | h1 <;> exact ⟨by linarith, by linarith⟩
    rw [hcongr, rectInt_add_continuous hR_cont hc_inv,
      rectInt_eq_zero_of_diff (by linarith) (by linarith) (hR_diff.mono hsub), zero_add,
      rectInt_const_mul, rectInt_inv_sub (by simp [ha]) (by simp [hb])
        (by simp; linarith) (by simp; linarith)]
    ring
  have hF_bd : ∀ x y : ℝ, a ≤ x → x ≤ b → 1 ≤ |y| →
      ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ C * ((1 + |y|) ^ B * rexp (-(y ^ 2))) :=
    fun x y hxa hxb hy ↦ by
      dsimp only [F]; rw [norm_div]
      have hden : 1 ≤ ‖(x : ℂ) + (y : ℂ) * I‖ := by
        have := Complex.abs_im_le_norm ((x : ℂ) + (y : ℂ) * I)
        simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
          Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add] at this
        linarith
      calc ‖H ((x : ℂ) + (y : ℂ) * I)‖ / ‖(x : ℂ) + (y : ℂ) * I‖
          ≤ ‖H ((x : ℂ) + (y : ℂ) * I)‖ := div_le_self (norm_nonneg _) hden
        _ ≤ C * (1 + |y|) ^ B * rexp (-(y ^ 2)) := hbound x y hxa hxb hy
        _ = C * ((1 + |y|) ^ B * rexp (-(y ^ 2))) := by ring
  have hF_vert : ∀ x : ℝ, a ≤ x → x ≤ b → x ≠ 0 →
      Integrable (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) := fun x hxa hxb hx0 ↦ by
    have hcont : Continuous (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y ↦ by
        have hmem : (x : ℂ) + (y : ℂ) * I ∈ U0 := by
          simp only [U0, Set.mem_ofPred_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero]
          exact ⟨by linarith, by linarith⟩
        have hne : (x : ℂ) + (y : ℂ) * I ≠ 0 := fun h ↦
          hx0 (by simpa using congrArg Complex.re h)
        have hHc : ContinuousAt (fun v : ℝ ↦ H ((x : ℂ) + (v : ℂ) * I)) y :=
          ContinuousAt.comp (g := H) (f := fun v : ℝ ↦ (x : ℂ) + (v : ℂ) * I)
            ((hdiff _ hmem).differentiableAt (hU0_open.mem_nhds hmem)).continuousAt (by fun_prop)
        exact hHc.div (by fun_prop) hne
    obtain ⟨Mc, hMc⟩ :=
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn hcont.continuousOn
    set Cdom : ℝ := max C (Mc * rexp 1)
    refine ((integrable_rpow_mul_exp_neg_sq B).const_mul Cdom).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : 1 ≤ |y|
    · exact (hF_bd x y hxa hxb hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hy
      have hym : y ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hy.le
      have hbd := hMc y hym
      have h1p : (1 : ℝ) ≤ (1 + |y|) ^ B := Real.one_le_rpow (by linarith [abs_nonneg y]) hB
      have hexp1 : rexp (-1) ≤ rexp (-(y ^ 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith [hym.1]) hym.2])
      have hMc_nn : 0 ≤ Mc := (norm_nonneg _).trans hbd
      calc ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ Mc := hbd
        _ = Mc * rexp 1 * (1 * rexp (-1)) := by
            rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ Cdom * ((1 + |y|) ^ B * rexp (-(y ^ 2))) :=
            mul_le_mul (le_max_right _ _)
              (mul_le_mul h1p hexp1 (Real.exp_pos _).le (by positivity))
              (by positivity) (by positivity)
  have hint_b := hF_vert b (by linarith) le_rfl hb.ne'
  have hint_a := hF_vert a le_rfl (by linarith) ha.ne
  have hhoriz : ∀ σ : ℝ, |σ| = 1 →
      Tendsto (fun U : ℝ ↦ ∫ x : ℝ in a..b, F ((x : ℂ) + ((σ * U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun σ hσ ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set k : ℕ := ⌈B⌉₊
    set Ch : ℝ := (b - a) * C * (k.factorial : ℝ) * rexp 2
    have htail : Tendsto (fun U : ℝ ↦ Ch * rexp (-(U ^ 2 / 2))) atTop (𝓝 0) := by
      have hlim : Tendsto (fun U : ℝ ↦ rexp (-(U ^ 2 / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)))
      simpa using hlim.const_mul Ch
    refine squeeze_zero_norm' ?_ htail
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with U hU
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hσU : |σ * U| = U := by rw [abs_mul, hσ, one_mul, abs_of_nonneg (by linarith)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
      (C := C * ((1 + U) ^ B * rexp (-(U ^ 2)))) fun x hx ↦ by
        rw [Set.uIoc_of_le (by linarith : a ≤ b)] at hx
        have h := hF_bd x (σ * U) hx.1.le hx.2 (by rw [hσU]; exact hU)
        have hsq : (σ * U) ^ 2 = U ^ 2 := by rw [← sq_abs (σ * U), hσU]
        simpa only [hσU, hsq] using h
    have hpow : (1 + U) ^ B * rexp (-(U ^ 2)) ≤
        (k.factorial : ℝ) * rexp 2 * rexp (-(U ^ 2 / 2)) := by
      have h1 : (1 + U) ^ B ≤ (1 + U) ^ k := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil _)
      have h2 : (1 + U) ^ k ≤ (k.factorial : ℝ) * rexp (1 + U) :=
        ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
          (Real.pow_div_factorial_le_exp (1 + U) (by linarith) k)).trans_eq (mul_comm _ _)
      calc (1 + U) ^ B * rexp (-(U ^ 2))
          ≤ (k.factorial : ℝ) * rexp (1 + U) * rexp (-(U ^ 2)) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
        _ = (k.factorial : ℝ) * rexp (1 + U + -(U ^ 2)) := by rw [mul_assoc, ← Real.exp_add]
        _ ≤ (k.factorial : ℝ) * rexp (2 + -(U ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (by nlinarith [sq_nonneg (U - 1)])) (by positivity)
        _ = (k.factorial : ℝ) * rexp 2 * rexp (-(U ^ 2 / 2)) := by
            rw [Real.exp_add, mul_assoc]
    refine hbd.trans ?_
    rw [abs_of_nonneg (by linarith : 0 ≤ b - a)]
    calc C * ((1 + U) ^ B * rexp (-(U ^ 2))) * (b - a)
        = (b - a) * C * ((1 + U) ^ B * rexp (-(U ^ 2))) := by ring
      _ ≤ (b - a) * C * ((k.factorial : ℝ) * rexp 2 * rexp (-(U ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left hpow (mul_nonneg (by linarith) hC)
      _ = Ch * rexp (-(U ^ 2 / 2)) := by dsimp only [Ch]; ring
  have hlim : Tendsto (fun U : ℝ ↦ rectInt F a b (-U) U) atTop
      (𝓝 (I * (∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)))) := by
    have hbot : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in a..b, F ((x : ℂ) + ((-U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by simpa [neg_one_mul] using hhoriz (-1) (by norm_num)
    have htop : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in a..b, F ((x : ℂ) + (U : ℂ) * I))
        atTop (𝓝 0) := by simpa [one_mul] using hhoriz 1 (by norm_num)
    have hright :=
      (intervalIntegral_tendsto_integral hint_b tendsto_neg_atTop_atBot tendsto_id).const_mul I
    have hleft :=
      (intervalIntegral_tendsto_integral hint_a tendsto_neg_atTop_atBot tendsto_id).const_mul I
    simpa only [rectInt_def, Complex.ofReal_neg, sub_zero, zero_add, id_eq] using
      ((hbot.sub htop).add hright).sub hleft
  have hEq := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with _ hU
    exact (hrect_U _ hU).symm)) hlim
  have h2piI : (2 * (π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  apply mul_left_cancel₀ h2piI
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set Ab : ℂ := ∫ y : ℝ, F ((b : ℂ) + (y : ℂ) * I)
  set Aa : ℂ := ∫ y : ℝ, F ((a : ℂ) + (y : ℂ) * I)
  change 2 * (π : ℂ) * I * ((1 / (2 * (π : ℂ))) * Ab - (1 / (2 * (π : ℂ))) * Aa) =
    2 * (π : ℂ) * I * H 0
  calc 2 * (π : ℂ) * I * ((1 / (2 * (π : ℂ))) * Ab - (1 / (2 * (π : ℂ))) * Aa)
      = I * Ab - I * Aa := by field_simp [hpi]
    _ = 2 * (π : ℂ) * I * H 0 := hEq.symm

private noncomputable def zetaPoleFactor (z : ℂ) : ℂ := riemannZeta₁ z ^ 2

private lemma zetaPoleFactor_one : zetaPoleFactor 1 = 1 := by
  simp [zetaPoleFactor]

private lemma differentiableOn_zetaPoleFactor :
    DifferentiableOn ℂ zetaPoleFactor {z : ℂ | 0 < z.re} :=
  (differentiable_riemannZeta₁.pow 2).differentiableOn

private lemma zetaPoleFactor_eq_mul_sq {z : ℂ} (hz1 : z ≠ 1) :
    (riemannZeta z) ^ 2 = zetaPoleFactor z / (z - 1) ^ 2 := by
  rw [zetaPoleFactor, riemannZeta_eq_inv_sub_mul hz1]; field_simp

private lemma zeta_sq_main_shift {Cs Bs : ℝ} (hCs : 0 < Cs) (hBs : 0 ≤ Bs)
    (hζ_strip : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 3 / 2 → 1 ≤ |s.im| →
      ‖riemannZeta s‖ ≤ Cs * (1 + |s.im|) ^ Bs)
    {M : ℕ} (hM : 1 ≤ M) {t : ℝ} (ht : 2 ≤ |t|) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    let F : ℂ → ℂ := fun w ↦
      (riemannZeta (s + w)) ^ 2 * (M : ℂ) ^ w * cexp (w ^ 2) / w
    Integrable (fun y : ℝ ↦ F ((1 : ℂ) + (y : ℂ) * I)) ∧
    Integrable (fun y : ℝ ↦ F ((-1 : ℂ) + (y : ℂ) * I)) ∧
    ∃ R : ℂ,
      ‖R‖ ≤ rexp (1 / 4) * (‖deriv zetaPoleFactor 1‖ + 4) *
        √M * (1 + Real.log M + |t|) * rexp (-(t ^ 2)) ∧
      (riemannZeta s) ^ 2 + R =
        (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I)) -
          (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I)) := by
  intro s F
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set Cg : ℝ := ‖deriv zetaPoleFactor 1‖
  set p : ℂ := 1 - s
  have hp_re : p.re = 1 / 2 := by simp [p, s]; norm_num
  have hp_im : p.im = -t := by simp [p, s]
  have hp_ne : p ≠ 0 := fun h ↦ by rw [h, Complex.zero_re] at hp_re; norm_num at hp_re
  have hp_norm_ge : 2 ≤ ‖p‖ := by
    have := Complex.abs_im_le_norm p; rw [hp_im, abs_neg] at this; linarith
  set q : ℂ → ℂ := fun w ↦ (M : ℂ) ^ w * cexp (w ^ 2) / w
  set h : ℂ → ℂ := fun w ↦ zetaPoleFactor (s + w) * q w
  have hq_deriv : HasDerivAt q
      ((((M : ℂ) ^ p * Complex.log (M : ℂ) * cexp (p ^ 2) +
        (M : ℂ) ^ p * (cexp (p ^ 2) * (2 * p))) * p -
        (M : ℂ) ^ p * cexp (p ^ 2) * 1) / p ^ 2) p := by
    have h1 : HasDerivAt (fun w : ℂ ↦ (M : ℂ) ^ w) ((M : ℂ) ^ p * Complex.log (M : ℂ)) p := by
      simpa using (hasDerivAt_id p).const_cpow (c := (M : ℂ)) (Or.inl hMne)
    have h2 : HasDerivAt (fun w : ℂ ↦ cexp (w ^ 2))
        (cexp (p ^ 2) * (2 * p)) p := by
      have hsq : HasDerivAt (fun w : ℂ ↦ w ^ 2) (2 * p) p := by
        simpa using hasDerivAt_pow 2 p
      exact (Complex.hasDerivAt_exp (p ^ 2)).comp p hsq
    exact (h1.mul h2).div (hasDerivAt_id p) hp_ne
  have hg_deriv : HasDerivAt (fun w : ℂ ↦ zetaPoleFactor (s + w))
      (deriv zetaPoleFactor 1) p := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    have h1 : (1 : ℂ) ∈ {z : ℂ | 0 < z.re} := by simp
    have hd : HasDerivAt zetaPoleFactor (deriv zetaPoleFactor 1) (s + p) := by
      rw [show s + p = 1 by simp [p]]
      exact ((differentiableOn_zetaPoleFactor 1 h1).differentiableAt (hopen.mem_nhds h1)).hasDerivAt
    have hadd : HasDerivAt (fun w : ℂ ↦ s + w) 1 p := by
      simpa using (hasDerivAt_id p).const_add s
    simpa only [Function.comp_def, mul_one] using hd.comp p hadd
  have hh_deriv : HasDerivAt h (deriv zetaPoleFactor 1 * q p +
      zetaPoleFactor (s + p) *
        ((((M : ℂ) ^ p * Complex.log (M : ℂ) * cexp (p ^ 2) +
          (M : ℂ) ^ p * (cexp (p ^ 2) * (2 * p))) * p -
          (M : ℂ) ^ p * cexp (p ^ 2) * 1) / p ^ 2)) p :=
    hg_deriv.mul hq_deriv
  set L₂ : ℂ := h p
  set L₁ : ℂ := deriv h p
  have hL₁_bd : ‖L₁‖ ≤ rexp (1 / 4) * (Cg + 4) * √M *
      (1 + Real.log M + |t|) * rexp (-(t ^ 2)) := by
    have hL₁_eq : L₁ = (M : ℂ) ^ p * cexp (p ^ 2) / p *
        (deriv zetaPoleFactor 1 + Complex.log (M : ℂ) + 2 * p - p⁻¹) := by
      rw [show L₁ = _ from hh_deriv.deriv, show s + p = 1 by simp [p], zetaPoleFactor_one, one_mul]
      dsimp only [q]; field_simp [hp_ne]; ring
    have hM_norm : ‖(M : ℂ) ^ p‖ = √M := by
      rw [norm_nat_cpow_eq hM, hp_re, Real.sqrt_eq_rpow]
    have hexp_norm : ‖cexp (p ^ 2)‖ = rexp (1 / 4) * rexp (-(t ^ 2)) := by
      have hre : (p ^ 2).re = 1 / 4 - t ^ 2 := by
        simp only [sq, Complex.mul_re, hp_re, hp_im]; ring
      rw [Complex.norm_exp, hre, show 1 / 4 - t ^ 2 = 1 / 4 + -(t ^ 2) by ring, Real.exp_add]
    have hlogM_norm : ‖Complex.log (M : ℂ)‖ = Real.log M := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_log hMpos.le, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg (Nat.one_le_cast.mpr hM))]
    have hp_norm_le : ‖p‖ ≤ 1 + |t| := by
      calc ‖p‖ = ‖((1 / 2 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I‖ := by
            congr 1; apply Complex.ext <;> simp [p, s]; norm_num
        _ ≤ ‖((1 / 2 : ℝ) : ℂ)‖ + ‖((-t : ℝ) : ℂ) * I‖ := norm_add_le _ _
        _ = 1 / 2 + |t| := by
            rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
              Real.norm_eq_abs, Real.norm_eq_abs, abs_neg]; norm_num
        _ ≤ 1 + |t| := by linarith
    have hfac : ‖deriv zetaPoleFactor 1 + Complex.log (M : ℂ) + 2 * p - p⁻¹‖ ≤
        (Cg + 4) * (1 + Real.log M + |t|) := by
      have hinv : ‖p⁻¹‖ ≤ 1 := by
        rw [norm_inv]; exact inv_le_one_of_one_le₀ (by linarith)
      have h1 := norm_sub_le (deriv zetaPoleFactor 1 + Complex.log (M : ℂ) + 2 * p) p⁻¹
      have h2 := norm_add_le (deriv zetaPoleFactor 1 + Complex.log (M : ℂ)) (2 * p)
      have h3 := norm_add_le (deriv zetaPoleFactor 1) (Complex.log (M : ℂ))
      rw [norm_mul, Complex.norm_ofNat] at h2
      rw [hlogM_norm] at h3
      have hCg_nn : 0 ≤ Cg := norm_nonneg _
      nlinarith [abs_nonneg t, Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM)]
    rw [hL₁_eq, norm_mul, norm_div, norm_mul, hM_norm, hexp_norm]
    have hdiv_le : √M * (rexp (1 / 4) * rexp (-(t ^ 2))) / ‖p‖ ≤
        √M * (rexp (1 / 4) * rexp (-(t ^ 2))) :=
      div_le_self (by positivity) (by linarith)
    calc √M * (rexp (1 / 4) * rexp (-(t ^ 2))) / ‖p‖ *
          ‖deriv zetaPoleFactor 1 + Complex.log (M : ℂ) + 2 * p - p⁻¹‖
        ≤ (√M * (rexp (1 / 4) * rexp (-(t ^ 2)))) *
            ((Cg + 4) * (1 + Real.log M + |t|)) :=
          mul_le_mul hdiv_le hfac (norm_nonneg _) (by positivity)
      _ = rexp (1 / 4) * (Cg + 4) * √M *
            (1 + Real.log M + |t|) * rexp (-(t ^ 2)) := by ring
  set G0 : ℂ → ℂ := fun w ↦ (riemannZeta (s + w)) ^ 2 * (M : ℂ) ^ w * cexp (w ^ 2)
  set R_main : ℂ → ℂ := fun w ↦
    if w = 0 then dslope G0 0 0 - L₂ * ((0 - p) ^ 2)⁻¹ - L₁ * (0 - p)⁻¹
    else if w = p then dslope (dslope h p) p p - (riemannZeta s) ^ 2 * p⁻¹
    else F w - (riemannZeta s) ^ 2 * w⁻¹ - L₂ * ((w - p) ^ 2)⁻¹ - L₁ * (w - p)⁻¹
  have hR_main_diff : Differentiable ℂ R_main := fun w ↦ by
    by_cases hw0 : w = 0
    · subst hw0
      have hopen : IsOpen ({p}ᶜ : Set ℂ) := isClosed_singleton.isOpen_compl
      have h0p : (0 : ℂ) ∈ ({p}ᶜ : Set ℂ) := hp_ne.symm
      have hG0_diff : DifferentiableOn ℂ G0 ({p}ᶜ : Set ℂ) := fun z hz ↦ by
        have hzp : z ≠ p := hz
        have hsz1 : s + z ≠ 1 := fun h1 ↦ hzp (by dsimp only [p]; linear_combination h1)
        have h1 : DifferentiableAt ℂ (fun w : ℂ ↦ (riemannZeta (s + w)) ^ 2) z :=
          ((differentiableAt_riemannZeta hsz1).comp z
            (differentiableAt_id.const_add s)).fun_pow 2
        have h2 : DifferentiableAt ℂ (fun w : ℂ ↦ (M : ℂ) ^ w) z :=
          differentiableAt_id.const_cpow (c := (M : ℂ)) (Or.inl hMne)
        have h3 : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (w ^ 2)) z :=
          Complex.differentiable_exp.differentiableAt.comp z (differentiableAt_id.fun_pow 2)
        exact ((h1.mul h2).mul h3).differentiableWithinAt
      have hd1 := ((Complex.differentiableOn_dslope (hopen.mem_nhds h0p)).mpr
        hG0_diff).differentiableAt (hopen.mem_nhds h0p)
      have hd2 : DifferentiableAt ℂ
          (fun z : ℂ ↦ L₂ * ((z - p) ^ 2)⁻¹ + L₁ * (z - p)⁻¹) 0 :=
        ((differentiableAt_const L₂).mul (((differentiableAt_id.sub_const p).pow 2).inv
          (pow_ne_zero 2 (sub_ne_zero.mpr hp_ne.symm)))).add
          ((differentiableAt_const L₁).mul ((differentiableAt_id.sub_const p).inv
            (sub_ne_zero.mpr hp_ne.symm)))
      refine (hd1.sub hd2).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds h0p] with z hz
      have hzp : z ≠ p := hz
      change R_main z = dslope G0 0 z - (L₂ * ((z - p) ^ 2)⁻¹ + L₁ * (z - p)⁻¹)
      by_cases hz0 : z = 0
      · subst hz0; dsimp only [R_main]; simp only [↓reduceIte]; ring
      · dsimp only [R_main, F]; simp only [hz0, hzp, ↓reduceIte]
        rw [dslope_of_ne _ hz0, slope_def_field, sub_zero]
        have hG00 : G0 0 = (riemannZeta s) ^ 2 := by simp [G0]
        rw [hG00]; dsimp only [G0]; field_simp [hz0]; ring
    · by_cases hwp : w = p
      · subst hwp
        set Up : Set ℂ := {z : ℂ | 0 < (s + z).re} ∩ ({0}ᶜ : Set ℂ)
        have hUp_open : IsOpen Up :=
          (isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.add
            continuous_id))).inter isClosed_singleton.isOpen_compl
        have hpUp : p ∈ Up := ⟨by simp [p], hp_ne⟩
        have hh_diff : DifferentiableOn ℂ h Up := fun z hz ↦ by
          have hsz : 0 < (s + z).re := hz.1
          have hz0 : z ≠ 0 := hz.2
          have hopen0 : IsOpen {u : ℂ | 0 < u.re} :=
            isOpen_lt continuous_const Complex.continuous_re
          have h1 : DifferentiableAt ℂ (fun u : ℂ ↦ zetaPoleFactor (s + u)) z :=
            ((differentiableOn_zetaPoleFactor _ hsz).differentiableAt
              (hopen0.mem_nhds hsz)).comp z (differentiableAt_id.const_add s)
          have h2 : DifferentiableAt ℂ q z :=
            ((differentiableAt_id.const_cpow (c := (M : ℂ)) (Or.inl hMne)).mul
              (Complex.differentiable_exp.differentiableAt.comp z
                (differentiableAt_id.pow 2))).div differentiableAt_id hz0
          exact (h1.mul h2).differentiableWithinAt
        have hd1 : DifferentiableOn ℂ (dslope h p) Up :=
          (Complex.differentiableOn_dslope (hUp_open.mem_nhds hpUp)).mpr hh_diff
        have hd2 : DifferentiableAt ℂ (dslope (dslope h p) p) p :=
          ((Complex.differentiableOn_dslope (hUp_open.mem_nhds hpUp)).mpr hd1).differentiableAt
            (hUp_open.mem_nhds hpUp)
        have hd3 : DifferentiableAt ℂ (fun z : ℂ ↦ (riemannZeta s) ^ 2 * z⁻¹) p :=
          (differentiableAt_const _).mul (differentiableAt_id.inv hp_ne)
        refine (hd2.sub hd3).congr_of_eventuallyEq ?_
        filter_upwards [hUp_open.mem_nhds hpUp] with z hz
        have hz0 : z ≠ 0 := hz.2
        change R_main z = dslope (dslope h p) p z - (riemannZeta s) ^ 2 * z⁻¹
        by_cases hzp : z = p
        · subst hzp; dsimp only [R_main]; simp only [hp_ne, ↓reduceIte]
        · dsimp only [R_main]; simp only [hz0, hzp, ↓reduceIte]
          rw [dslope_of_ne _ hzp, slope_def_field, dslope_of_ne _ hzp, slope_def_field,
            dslope_same]
          have hFz : F z = h z / (z - p) ^ 2 := by
            have hsz1 : s + z ≠ 1 := fun h1 ↦ hzp (by dsimp only [p]; linear_combination h1)
            dsimp only [F, h, q]
            rw [zetaPoleFactor_eq_mul_sq hsz1, show s + z - 1 = z - p by simp [p]; ring]
            ring
          rw [hFz]
          have hzp_ne : z - p ≠ 0 := sub_ne_zero.mpr hzp
          dsimp only [L₁, L₂]; field_simp [hzp_ne]; ring
      · have hopen : IsOpen (({0, p} : Set ℂ)ᶜ) :=
          (isClosed_singleton.union isClosed_singleton).isOpen_compl
        have hw_mem : w ∈ (({0, p} : Set ℂ)ᶜ) := by simp [hw0, hwp]
        have hsz1 : s + w ≠ 1 := fun h1 ↦ hwp (by dsimp only [p]; linear_combination h1)
        have hFd : DifferentiableAt ℂ F w := by
          have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (riemannZeta (s + z)) ^ 2) w :=
            ((differentiableAt_riemannZeta hsz1).comp w
              (differentiableAt_id.const_add s)).fun_pow 2
          have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ (M : ℂ) ^ z) w :=
            differentiableAt_id.const_cpow (c := (M : ℂ)) (Or.inl hMne)
          have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ cexp (z ^ 2)) w :=
            Complex.differentiable_exp.differentiableAt.comp w (differentiableAt_id.fun_pow 2)
          exact ((h1.mul h2).mul h3).div differentiableAt_id hw0
        have hP0 : DifferentiableAt ℂ (fun z : ℂ ↦ (riemannZeta s) ^ 2 * z⁻¹) w :=
          (differentiableAt_const _).mul (differentiableAt_id.inv hw0)
        have hP2 : DifferentiableAt ℂ (fun z : ℂ ↦ L₂ * ((z - p) ^ 2)⁻¹) w :=
          (differentiableAt_const _).mul
            (((differentiableAt_id.sub_const p).pow 2).inv (pow_ne_zero 2 (sub_ne_zero.mpr hwp)))
        have hP1 : DifferentiableAt ℂ (fun z : ℂ ↦ L₁ * (z - p)⁻¹) w :=
          (differentiableAt_const _).mul
            ((differentiableAt_id.sub_const p).inv (sub_ne_zero.mpr hwp))
        refine (((hFd.sub hP0).sub hP2).sub hP1).congr_of_eventuallyEq ?_
        filter_upwards [hopen.mem_nhds hw_mem] with z hz
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz
        dsimp only [R_main]; simp only [hz.1, hz.2, ↓reduceIte]; rfl
  have hrect_F : ∀ U : ℝ, |t| + 1 ≤ U →
      rectInt F (-1) 1 (-U) U = 2 * (π : ℂ) * I * ((riemannZeta s) ^ 2 + L₁) := fun U hU ↦ by
    have hpu1 : -U < p.im := by rw [hp_im]; linarith [le_abs_self t]
    have hpu2 : p.im < U := by rw [hp_im]; linarith [neg_abs_le t]
    have hUpos : 0 < U := by linarith [abs_nonneg t]
    set E := Set.uIcc (-1 : ℝ) 1 ×ℂ {-U, U} ∪ {-1, 1} ×ℂ Set.uIcc (-U) U
    have hoff : ∀ z ∈ E, z ≠ 0 ∧ z ≠ p := fun z hz ↦ by
      simp only [E, Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hz
      constructor
      · rintro rfl; rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩ <;> simp at h1 <;> linarith
      · rintro rfl; rcases hz with ⟨_, h1 | h1⟩ | ⟨h1 | h1, _⟩ <;> linarith
    have hcongr : rectInt F (-1) 1 (-U) U =
        rectInt (fun z ↦ R_main z + (riemannZeta s) ^ 2 * (z - 0)⁻¹ +
          (L₂ * ((z - p) ^ 2)⁻¹ + L₁ * (z - p)⁻¹)) (-1) 1 (-U) U := by
      refine rectInt_congr (fun x hx ↦ ?_) (fun x hx ↦ ?_) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      · have hne := hoff ((x : ℂ) + ((-U : ℝ) : ℂ) * I)
          (Or.inl (Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩))
        dsimp only [R_main]; simp only [hne.1, hne.2, ↓reduceIte, sub_zero]; ring
      · have hne := hoff ((x : ℂ) + (U : ℂ) * I)
          (Or.inl (Complex.mem_reProdIm.mpr ⟨by simpa using hx, by simp⟩))
        dsimp only [R_main]; simp only [hne.1, hne.2, ↓reduceIte, sub_zero]; ring
      · have hne := hoff (((1 : ℝ) : ℂ) + (y : ℂ) * I)
          (Or.inr (Complex.mem_reProdIm.mpr ⟨by simp, by simpa using hy⟩))
        dsimp only [R_main]; simp only [hne.1, hne.2, ↓reduceIte, sub_zero]; ring
      · have hne := hoff (((-1 : ℝ) : ℂ) + (y : ℂ) * I)
          (Or.inr (Complex.mem_reProdIm.mpr ⟨by simp, by simpa using hy⟩))
        dsimp only [R_main]; simp only [hne.1, hne.2, ↓reduceIte, sub_zero]; ring
    have hc0 : ContinuousOn (fun z : ℂ ↦ (riemannZeta s) ^ 2 * (z - 0)⁻¹) E :=
      continuousOn_const.mul (continuousOn_rectEdges_inv_sub (p := (0 : ℂ)) (a := -1) (b := 1)
        (c := -U) (d := U) (by norm_num) (by norm_num)
        (by intro h; simp at h; linarith) (by intro h; simp at h; linarith))
    have hcp_base : ContinuousOn (fun z : ℂ ↦ (z - p)⁻¹) E :=
      continuousOn_rectEdges_inv_sub (p := p) (a := -1) (b := 1) (c := -U) (d := U)
        (by linarith) (by linarith) hpu1.ne' hpu2.ne
    have hcp : ContinuousOn (fun z : ℂ ↦ L₁ * (z - p)⁻¹) E :=
      continuousOn_const.mul hcp_base
    have hcp2 : ContinuousOn (fun z : ℂ ↦ L₂ * ((z - p) ^ 2)⁻¹) E :=
      continuousOn_const.mul ((hcp_base.pow 2).congr fun z _ ↦ by simp [inv_pow])
    have hRc : ContinuousOn R_main E := hR_main_diff.continuous.continuousOn
    have hRc0 : ContinuousOn (fun z : ℂ ↦ R_main z + (riemannZeta s) ^ 2 * (z - 0)⁻¹) E :=
      hRc.add hc0
    have hcp12 : ContinuousOn (fun z : ℂ ↦ L₂ * ((z - p) ^ 2)⁻¹ + L₁ * (z - p)⁻¹) E :=
      hcp2.add hcp
    rw [hcongr,
      rectInt_add_continuous hRc0 hcp12,
      rectInt_add_continuous hRc hc0,
      rectInt_add_continuous hcp2 hcp,
      rectInt_eq_zero_of_diff (by norm_num) (by linarith) hR_main_diff.differentiableOn, zero_add,
      rectInt_const_mul, rectInt_const_mul, rectInt_const_mul,
      rectInt_inv_sub (by norm_num) (by norm_num) (by simp; linarith) (by simp; linarith),
      rectInt_inv_sub_sq (by linarith) (by linarith) hpu1.ne' hpu2.ne,
      rectInt_inv_sub (by linarith) (by linarith) hpu1 hpu2]
    ring
  have hF_strip : ∀ x y : ℝ, -1 ≤ x → x ≤ 1 → |t| + 1 ≤ |y| →
      ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤
        rexp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs) *
          ((1 + |y|) ^ (2 * Bs) * rexp (-(y ^ 2))) := fun x y hx_lo hx_hi hy ↦ by
    set w : ℂ := (x : ℂ) + (y : ℂ) * I
    have him : (s + w).im = t + y := by simp [s, w]
    have him1 : 1 ≤ |(s + w).im| := by
      rw [him]
      have := abs_add_le (t + y) (-t); rw [show t + y + -t = y by ring, abs_neg] at this; linarith
    have hre_lo : (-1 / 2 : ℝ) ≤ (s + w).re := by simp [s, w]; linarith
    have hre_hi : (s + w).re ≤ 3 / 2 := by simp [s, w]; linarith
    have hζ_bd := hζ_strip (s + w) hre_lo hre_hi him1
    have h1y : 1 + |(s + w).im| ≤ (1 + |t|) * (1 + |y|) := by
      rw [him]; have := abs_add_le t y; nlinarith [abs_nonneg t, abs_nonneg y]
    have hexp : ‖cexp (w ^ 2)‖ ≤ rexp 1 * rexp (-(y ^ 2)) := by
      have hre : (w ^ 2).re = x ^ 2 - y ^ 2 := by simp [w, sq, Complex.mul_re]
      rw [Complex.norm_exp, hre, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith : -1 ≤ x) hx_hi])
    have hMw : ‖(M : ℂ) ^ w‖ ≤ (M : ℝ) := by
      calc ‖(M : ℂ) ^ w‖ = (M : ℝ) ^ x := by rw [norm_nat_cpow_eq hM]; simp [w]
        _ ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM) hx_hi
        _ = (M : ℝ) := Real.rpow_one _
    have hden : 1 ≤ ‖w‖ := by
      have := Complex.abs_im_le_norm w; simp [w] at this; linarith [abs_nonneg t]
    dsimp only [F]; rw [norm_div, norm_mul, norm_mul, norm_pow]
    calc ‖riemannZeta (s + w)‖ ^ 2 * ‖(M : ℂ) ^ w‖ * ‖cexp (w ^ 2)‖ / ‖w‖
        ≤ ‖riemannZeta (s + w)‖ ^ 2 * ‖(M : ℂ) ^ w‖ * ‖cexp (w ^ 2)‖ :=
          div_le_self (by positivity) hden
      _ ≤ (Cs * ((1 + |t|) * (1 + |y|)) ^ Bs) ^ 2 * (M : ℝ) *
            (rexp 1 * rexp (-(y ^ 2))) := by
          have hζ2 : ‖riemannZeta (s + w)‖ ^ 2 ≤ (Cs * ((1 + |t|) * (1 + |y|)) ^ Bs) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _)
              (hζ_bd.trans (mul_le_mul_of_nonneg_left
                (Real.rpow_le_rpow (by positivity) h1y hBs) hCs.le)) 2
          exact mul_le_mul (mul_le_mul hζ2 hMw (norm_nonneg _) (by positivity))
            hexp (norm_nonneg _) (by positivity)
      _ = rexp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs) *
            ((1 + |y|) ^ (2 * Bs) * rexp (-(y ^ 2))) := by
          rw [mul_pow, Real.mul_rpow (by positivity) (by positivity), mul_pow,
            ← Real.rpow_natCast ((1 + |t|) ^ Bs), ← Real.rpow_natCast ((1 + |y|) ^ Bs),
            ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
            show Bs * (2 : ℕ) = 2 * Bs by push_cast; ring]
          ring
  have hF_vert : ∀ x : ℝ, -1 ≤ x → x ≤ 1 → x ≠ 0 → x ≠ 1 / 2 →
      Integrable (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) := fun x hx_lo hx_hi hx0 hxh ↦ by
    have hcont : Continuous (fun y : ℝ ↦ F ((x : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y ↦ by
        have hne1 : s + ((x : ℂ) + (y : ℂ) * I) ≠ 1 := fun h1 ↦
          hxh (by have := congrArg Complex.re h1; simp [s] at this; linarith)
        have hne0 : (x : ℂ) + (y : ℂ) * I ≠ 0 := fun h0 ↦
          hx0 (by simpa using congrArg Complex.re h0)
        have h1 : ContinuousAt (fun v : ℝ ↦
            (riemannZeta (s + ((x : ℂ) + (v : ℂ) * I))) ^ 2) y :=
          (ContinuousAt.comp (g := riemannZeta)
            (f := fun v : ℝ ↦ s + ((x : ℂ) + (v : ℂ) * I))
            (differentiableAt_riemannZeta hne1).continuousAt (by fun_prop)).pow 2
        have h2 : ContinuousAt (fun v : ℝ ↦ (M : ℂ) ^ ((x : ℂ) + (v : ℂ) * I)) y :=
          (Continuous.const_cpow (by fun_prop) (Or.inl hMne)).continuousAt
        have h3 : ContinuousAt (fun v : ℝ ↦
            cexp (((x : ℂ) + (v : ℂ) * I) ^ 2)) y := by fun_prop
        exact ((h1.mul h2).mul h3).div (by fun_prop) hne0
    set R₀ : ℝ := |t| + 1
    obtain ⟨Mc, hMc⟩ :=
      (isCompact_Icc (a := -R₀) (b := R₀)).exists_bound_of_continuousOn hcont.continuousOn
    set Cdom : ℝ := max (rexp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs))
      (Mc * rexp (R₀ ^ 2))
    refine ((integrable_rpow_mul_exp_neg_sq (2 * Bs)).const_mul Cdom).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : R₀ ≤ |y|
    · exact (hF_strip x y hx_lo hx_hi hy).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · push Not at hy
      have hym : y ∈ Set.Icc (-R₀) R₀ := abs_le.mp hy.le
      have hbd := hMc y hym
      have h1p : (1 : ℝ) ≤ (1 + |y|) ^ (2 * Bs) :=
        Real.one_le_rpow (by linarith [abs_nonneg y]) (by linarith)
      have hexpR : rexp (-(R₀ ^ 2)) ≤ rexp (-(y ^ 2)) :=
        Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith [hym.1]) hym.2])
      have hMc_nn : 0 ≤ Mc := (norm_nonneg _).trans hbd
      calc ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ Mc := hbd
        _ = Mc * rexp (R₀ ^ 2) * (1 * rexp (-(R₀ ^ 2))) := by
            rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ Cdom * ((1 + |y|) ^ (2 * Bs) * rexp (-(y ^ 2))) :=
            mul_le_mul (le_max_right _ _)
              (mul_le_mul h1p hexpR (Real.exp_pos _).le (by positivity))
              (by positivity) (by positivity)
  have hint_pos := hF_vert 1 (by norm_num) le_rfl (by norm_num) (by norm_num)
  have hint_neg := hF_vert (-1) le_rfl (by norm_num) (by norm_num) (by norm_num)
  have hhoriz_F : ∀ σ : ℝ, |σ| = 1 →
      Tendsto (fun U : ℝ ↦ ∫ x : ℝ in (-1 : ℝ)..1, F ((x : ℂ) + ((σ * U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := fun σ hσ ↦ by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    set k : ℕ := ⌈2 * Bs⌉₊
    set Ch : ℝ := 2 * (rexp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs)) *
      (k.factorial : ℝ) * rexp 2
    have htail : Tendsto (fun U : ℝ ↦ Ch * rexp (-(U ^ 2 / 2))) atTop (𝓝 0) := by
      have hlim : Tendsto (fun U : ℝ ↦ rexp (-(U ^ 2 / 2))) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)))
      simpa using hlim.const_mul Ch
    refine squeeze_zero_norm' ?_ htail
    filter_upwards [eventually_ge_atTop (|t| + 1)] with U hU
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    have hσU : |σ * U| = U := by
      rw [abs_mul, hσ, one_mul, abs_of_nonneg (by linarith [abs_nonneg t])]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (-1 : ℝ)) (b := 1)
      (C := rexp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs) *
        ((1 + U) ^ (2 * Bs) * rexp (-(U ^ 2)))) fun x hx ↦ by
        rw [Set.uIoc_of_le (by norm_num)] at hx
        have h := hF_strip x (σ * U) hx.1.le hx.2 (by rw [hσU]; exact hU)
        have hsq : (σ * U) ^ 2 = U ^ 2 := by rw [← sq_abs (σ * U), hσU]
        simpa only [hσU, hsq] using h
    have hpow : (1 + U) ^ (2 * Bs) * rexp (-(U ^ 2)) ≤
        (k.factorial : ℝ) * rexp 2 * rexp (-(U ^ 2 / 2)) := by
      have h1 : (1 + U) ^ (2 * Bs) ≤ (1 + U) ^ k := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (Nat.le_ceil _)
      have h2 : (1 + U) ^ k ≤ (k.factorial : ℝ) * rexp (1 + U) :=
        ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))).mp
          (Real.pow_div_factorial_le_exp (1 + U) (by linarith [abs_nonneg t]) k)).trans_eq
          (mul_comm _ _)
      calc (1 + U) ^ (2 * Bs) * rexp (-(U ^ 2))
          ≤ (k.factorial : ℝ) * rexp (1 + U) * rexp (-(U ^ 2)) :=
            mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
        _ = (k.factorial : ℝ) * rexp (1 + U + -(U ^ 2)) := by rw [mul_assoc, ← Real.exp_add]
        _ ≤ (k.factorial : ℝ) * rexp (2 + -(U ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (by nlinarith [sq_nonneg (U - 1)])) (by positivity)
        _ = (k.factorial : ℝ) * rexp 2 * rexp (-(U ^ 2 / 2)) := by
            rw [Real.exp_add, mul_assoc]
    refine hbd.trans ?_
    rw [show |(1 : ℝ) - -1| = 2 by norm_num]
    calc rexp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs) *
          ((1 + U) ^ (2 * Bs) * rexp (-(U ^ 2))) * 2
        = 2 * (rexp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs)) *
            ((1 + U) ^ (2 * Bs) * rexp (-(U ^ 2))) := by ring
      _ ≤ 2 * (rexp 1 * (M : ℝ) * Cs ^ 2 * (1 + |t|) ^ (2 * Bs)) *
            ((k.factorial : ℝ) * rexp 2 * rexp (-(U ^ 2 / 2))) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = Ch * rexp (-(U ^ 2 / 2)) := by dsimp only [Ch]; ring
  have hlim_F : Tendsto (fun U : ℝ ↦ rectInt F (-1) 1 (-U) U) atTop
      (𝓝 (I * (∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I)) -
        I * (∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I)))) := by
    have hbot : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in (-1 : ℝ)..1, F ((x : ℂ) + ((-U : ℝ) : ℂ) * I))
        atTop (𝓝 0) := by simpa [neg_one_mul] using hhoriz_F (-1) (by norm_num)
    have htop : Tendsto (fun U : ℝ ↦ ∫ x : ℝ in (-1 : ℝ)..1, F ((x : ℂ) + (U : ℂ) * I))
        atTop (𝓝 0) := by simpa [one_mul] using hhoriz_F 1 (by norm_num)
    have hright :=
      (intervalIntegral_tendsto_integral hint_pos tendsto_neg_atTop_atBot tendsto_id).const_mul I
    have hleft :=
      (intervalIntegral_tendsto_integral hint_neg tendsto_neg_atTop_atBot tendsto_id).const_mul I
    simpa only [rectInt_def, Complex.ofReal_one, Complex.ofReal_neg, sub_zero, zero_add, id_eq]
      using ((hbot.sub htop).add hright).sub hleft
  have hEq_F := tendsto_nhds_unique (tendsto_const_nhds.congr' (by
    filter_upwards [eventually_ge_atTop (|t| + 1)] with _ hU
    exact (hrect_F _ hU).symm)) hlim_F
  have hmain : (riemannZeta s) ^ 2 + L₁ =
      (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I)) -
        (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I)) := by
    have h2piI : (2 * (π : ℂ) * I) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    apply mul_left_cancel₀ h2piI
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    set A1 : ℂ := ∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I)
    set A2 : ℂ := ∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I)
    rw [hEq_F]; field_simp [hpi]
  exact ⟨by simpa only [Complex.ofReal_one] using hint_pos,
    by simpa only [Complex.ofReal_neg, Complex.ofReal_one] using hint_neg,
    L₁, hL₁_bd, hmain⟩

private lemma zeta_sq_headDiv_shift {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    let H₁ : ℂ → ℂ := fun w ↦ headDiv M (s + w) * (M : ℂ) ^ w * cexp (w ^ 2)
    Integrable (fun y : ℝ ↦ H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) ∧
    (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₁ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
          ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) = headDiv M s := by
  intro s H₁
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM)]
  have hH₁_bd : ∀ x y : ℝ, -(1 / 4 : ℝ) ≤ x → x ≤ 1 →
      ‖H₁ ((x : ℂ) + (y : ℂ) * I)‖ ≤
        ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * rexp 1 * rexp (-(y ^ 2)) :=
    fun x y hx_lo hx_hi ↦ by
      have hhead : ‖headDiv M (s + ((x : ℂ) + (y : ℂ) * I))‖ ≤ (M : ℝ) * (1 + Real.log M) :=
        norm_headDiv_le_of_re_nonneg hM (by simp [s]; linarith)
      have hMw : ‖(M : ℂ) ^ ((x : ℂ) + (y : ℂ) * I)‖ ≤ (M : ℝ) := by
        calc ‖(M : ℂ) ^ ((x : ℂ) + (y : ℂ) * I)‖ = (M : ℝ) ^ x := by
              rw [norm_nat_cpow_eq hM]; simp
          _ ≤ (M : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM) hx_hi
          _ = (M : ℝ) := Real.rpow_one _
      have hexp : ‖cexp (((x : ℂ) + (y : ℂ) * I) ^ 2)‖ ≤
          rexp 1 * rexp (-(y ^ 2)) := by
        have hre : (((x : ℂ) + (y : ℂ) * I) ^ 2).re = x ^ 2 - y ^ 2 := by
          simp [sq, Complex.mul_re]
        rw [Complex.norm_exp, hre, ← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith [sq_le_sq' (by linarith : -1 ≤ x) hx_hi])
      dsimp only [H₁]; rw [norm_mul, norm_mul]
      calc ‖headDiv M (s + ((x : ℂ) + (y : ℂ) * I))‖ * ‖(M : ℂ) ^ ((x : ℂ) + (y : ℂ) * I)‖ *
            ‖cexp (((x : ℂ) + (y : ℂ) * I) ^ 2)‖
          ≤ ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * (rexp 1 * rexp (-(y ^ 2))) :=
            mul_le_mul (mul_le_mul hhead hMw (norm_nonneg _) (by positivity))
              hexp (norm_nonneg _) (by positivity)
        _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have hcont : Continuous
        (fun y : ℝ ↦ H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y ↦ by
        have hne : (1 : ℂ) + (y : ℂ) * I ≠ 0 := fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this
        have h1 : ContinuousAt (fun v : ℝ ↦ headDiv M (s + ((1 : ℂ) + (v : ℂ) * I))) y :=
          (differentiable_headDiv M).continuous.continuousAt.comp (by fun_prop)
        have h2 : ContinuousAt (fun v : ℝ ↦ (M : ℂ) ^ ((1 : ℂ) + (v : ℂ) * I)) y :=
          (Continuous.const_cpow (by fun_prop) (Or.inl hMne)).continuousAt
        have h3 : ContinuousAt (fun v : ℝ ↦ cexp (((1 : ℂ) + (v : ℂ) * I) ^ 2)) y := by
          fun_prop
        exact ((h1.mul h2).mul h3).div (by fun_prop) hne
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
      (((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * rexp 1)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    have hden : 1 ≤ ‖(1 : ℂ) + (y : ℂ) * I‖ := by
      simpa using Complex.abs_re_le_norm ((1 : ℂ) + (y : ℂ) * I)
    rw [norm_div]
    refine (div_le_self (norm_nonneg _) hden).trans ?_
    have h := hH₁_bd 1 y (by norm_num) le_rfl
    simpa only [Complex.ofReal_one, neg_mul, one_mul] using h
  · have hH₁_diff : DifferentiableOn ℂ H₁
        {w : ℂ | -(1 / 4 : ℝ) - 1 / 8 < w.re ∧ w.re < 1 + 1 / 8} := fun w _ ↦
      ((((differentiable_headDiv M).differentiableAt.comp w (differentiableAt_id.const_add s)).mul
        (differentiableAt_id.const_cpow (c := (M : ℂ)) (Or.inl hMne))).mul
        (Complex.differentiable_exp.differentiableAt.comp w
          (differentiableAt_id.pow 2))).differentiableWithinAt
    have h := vertical_shift_simple_pole (H := H₁) (a := -(1 / 4 : ℝ)) (b := 1)
      (C := ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * rexp 1) (B := 0)
      (by norm_num) (by norm_num) (by positivity) le_rfl hH₁_diff fun x y hxa hxb _ ↦ by
        rw [Real.rpow_zero, mul_one]; exact hH₁_bd x y hxa hxb
    have h0 : H₁ 0 = headDiv M s := by simp [H₁]
    simpa only [Complex.ofReal_one, Complex.ofReal_neg, h0] using h

private lemma zeta_sq_chi_headDiv_shift {Cχ : ℝ} (hCχ : 0 < Cχ)
    (hχ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
    let H₂ : ℂ → ℂ := fun w ↦
      (chiFactor (s + w)) ^ 2 * headDiv M (1 - s - w) * (M : ℂ) ^ w * cexp (w ^ 2)
    Integrable (fun y : ℝ ↦ H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I)) ∧
    (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₂ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) / (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I)) =
      (chiFactor s) ^ 2 * headDiv M (1 - s) := by
  intro s H₂
  have hMne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM)]
  have hH₂_bd : ∀ x y : ℝ, -1 ≤ x → x ≤ 1 / 4 →
      ‖H₂ ((x : ℂ) + (y : ℂ) * I)‖ ≤
        (Cχ ^ 2 * (1 + |t|) ^ 2 * ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * rexp 1) *
          (1 + |y|) ^ (2 : ℝ) * rexp (-(y ^ 2)) := fun x y hx_lo hx_hi ↦ by
    set w : ℂ := (x : ℂ) + (y : ℂ) * I
    have hsw_lo : -(1 / 2 : ℝ) ≤ (s + w).re := by simp [s, w]; linarith
    have hsw_hi : (s + w).re ≤ 3 / 4 := by simp [s, w]; linarith
    have hchi := hχ_bd (s + w) hsw_lo hsw_hi
    have hchi2 : ‖(chiFactor (s + w)) ^ 2‖ ≤ Cχ ^ 2 * (1 + |t|) ^ 2 * (1 + |y|) ^ (2 : ℝ) := by
      have hexp_le : 1 / 2 - (s + w).re ≤ 1 := by simp [s, w]; linarith
      have h1y : 1 + |(s + w).im| ≤ (1 + |t|) * (1 + |y|) := by
        rw [show (s + w).im = t + y by simp [s, w]]
        have := abs_add_le t y; nlinarith [abs_nonneg t, abs_nonneg y]
      have hrp : (1 + |(s + w).im|) ^ (1 / 2 - (s + w).re) ≤ (1 + |t|) * (1 + |y|) := by
        calc (1 + |(s + w).im|) ^ (1 / 2 - (s + w).re)
            ≤ (1 + |(s + w).im|) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg (s + w).im]) hexp_le
          _ = 1 + |(s + w).im| := Real.rpow_one _
          _ ≤ (1 + |t|) * (1 + |y|) := h1y
      rw [norm_pow]
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        (hchi.trans (mul_le_mul_of_nonneg_left hrp hCχ.le)) 2
      rw [mul_pow, mul_pow, ← Real.rpow_two (1 + |y|)] at hsq
      linarith
    have hhead : ‖headDiv M (1 - s - w)‖ ≤ (M : ℝ) * (1 + Real.log M) :=
      norm_headDiv_le_of_re_nonneg hM (by simp [s, w]; linarith)
    have hMw : ‖(M : ℂ) ^ w‖ ≤ (M : ℝ) := by
      calc ‖(M : ℂ) ^ w‖ = (M : ℝ) ^ x := by rw [norm_nat_cpow_eq hM]; simp [w]
        _ ≤ (M : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM) (by linarith)
        _ = (M : ℝ) := Real.rpow_one _
    have hexp : ‖cexp (w ^ 2)‖ ≤ rexp 1 * rexp (-(y ^ 2)) := by
      have hre : (w ^ 2).re = x ^ 2 - y ^ 2 := by simp [w, sq, Complex.mul_re]
      rw [Complex.norm_exp, hre, ← Real.exp_add]
      exact Real.exp_le_exp.mpr
        (by nlinarith [sq_le_sq' (by linarith : -1 ≤ x) (by linarith : x ≤ 1)])
    dsimp only [H₂]; rw [norm_mul, norm_mul, norm_mul]
    calc ‖chiFactor (s + w) ^ 2‖ * ‖headDiv M (1 - s - w)‖ * ‖(M : ℂ) ^ w‖ * ‖cexp (w ^ 2)‖
        ≤ (Cχ ^ 2 * (1 + |t|) ^ 2 * (1 + |y|) ^ (2 : ℝ)) *
            ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * (rexp 1 * rexp (-(y ^ 2))) := by
          gcongr
      _ = _ := by ring
  refine ⟨?_, ?_⟩
  · have hcont : Continuous
        (fun y : ℝ ↦ H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun y ↦ by
        have hne : (-1 : ℂ) + (y : ℂ) * I ≠ 0 := fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this
        have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
        have hmem : s + ((-1 : ℂ) + (y : ℂ) * I) ∈ {z : ℂ | z.re < 1} := by simp [s]; norm_num
        have h1 : ContinuousAt
            (fun v : ℝ ↦ (chiFactor (s + ((-1 : ℂ) + (v : ℂ) * I))) ^ 2) y :=
          (ContinuousAt.comp (g := chiFactor)
            (f := fun v : ℝ ↦ s + ((-1 : ℂ) + (v : ℂ) * I))
            ((differentiableOn_chiFactor _ hmem).differentiableAt
              (hopen.mem_nhds hmem)).continuousAt (by fun_prop)).pow 2
        have h2 : ContinuousAt (fun v : ℝ ↦ headDiv M (1 - s - ((-1 : ℂ) + (v : ℂ) * I))) y :=
          (differentiable_headDiv M).continuous.continuousAt.comp (by fun_prop)
        have h3 : ContinuousAt (fun v : ℝ ↦ (M : ℂ) ^ ((-1 : ℂ) + (v : ℂ) * I)) y :=
          (Continuous.const_cpow (by fun_prop) (Or.inl hMne)).continuousAt
        have h4 : ContinuousAt (fun v : ℝ ↦ cexp (((-1 : ℂ) + (v : ℂ) * I) ^ 2)) y := by
          fun_prop
        exact (((h1.mul h2).mul h3).mul h4).div (by fun_prop) hne
    refine ((integrable_rpow_mul_exp_neg_sq 2).const_mul
      (Cχ ^ 2 * (1 + |t|) ^ 2 * ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * rexp 1)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
    have hden : 1 ≤ ‖(-1 : ℂ) + (y : ℂ) * I‖ := by
      simpa using Complex.abs_re_le_norm ((-1 : ℂ) + (y : ℂ) * I)
    rw [norm_div]
    refine (div_le_self (norm_nonneg _) hden).trans ?_
    have h := hH₂_bd (-1) y le_rfl (by norm_num)
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, mul_assoc] using h
  · have hH₂_diff : DifferentiableOn ℂ H₂
        {w : ℂ | (-1 : ℝ) - 1 / 8 < w.re ∧ w.re < 1 / 4 + 1 / 8} := fun w hw ↦ by
      have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
      have hsw : s + w ∈ {z : ℂ | z.re < 1} := by simp [s]; linarith [hw.2]
      have h1 : DifferentiableAt ℂ (fun z : ℂ ↦ (chiFactor (s + z)) ^ 2) w :=
        (((differentiableOn_chiFactor _ hsw).differentiableAt (hopen.mem_nhds hsw)).comp w
          (differentiableAt_id.const_add s)).pow 2
      have h2 : DifferentiableAt ℂ (fun z : ℂ ↦ headDiv M (1 - s - z)) w :=
        (differentiable_headDiv M).differentiableAt.comp w
          ((differentiableAt_const _).sub differentiableAt_id)
      have h3 : DifferentiableAt ℂ (fun z : ℂ ↦ (M : ℂ) ^ z) w :=
        differentiableAt_id.const_cpow (Or.inl hMne)
      have h4 : DifferentiableAt ℂ (fun z : ℂ ↦ cexp (z ^ 2)) w :=
        Complex.differentiable_exp.differentiableAt.comp w (differentiableAt_id.pow 2)
      exact (((h1.mul h2).mul h3).mul h4).differentiableWithinAt
    have h := vertical_shift_simple_pole (H := H₂) (a := -1) (b := 1 / 4)
      (C := Cχ ^ 2 * (1 + |t|) ^ 2 * ((M : ℝ) * (1 + Real.log M)) * (M : ℝ) * rexp 1)
      (B := 2) (by norm_num) (by norm_num) (by positivity) (by norm_num) hH₂_diff
      fun x y hxa hxb _ ↦ hH₂_bd x y hxa hxb
    have h0 : H₂ 0 = (chiFactor s) ^ 2 * headDiv M (1 - s) := by simp [H₂]
    simpa only [Complex.ofReal_neg, Complex.ofReal_one, h0] using h

theorem exists_zeta_sq_decomposition :
    ∃ C_res : ℝ, 0 < C_res ∧ ∀ (M : ℕ), 1 ≤ M → ∀ t : ℝ, 2 ≤ |t| →
      let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
      ∃ R : ℂ, ‖R‖ ≤ C_res * √M * (1 + Real.log M + |t|) * rexp (-(t ^ 2)) ∧
        (riemannZeta s) ^ 2 =
          headDiv M s + (chiFactor s) ^ 2 * headDiv M (1 - s) - R +
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, headDiv M (s + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              (M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              cexp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
              ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) +
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, tailDiv M (s + (1 : ℂ) + (y : ℂ) * I) *
              (M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
              cexp (((1 : ℂ) + (y : ℂ) * I) ^ 2) /
              ((1 : ℂ) + (y : ℂ) * I)) -
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, (chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
              headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) *
              (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
              (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) -
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, (chiFactor (s + (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
              tailDiv M (1 - s - ((-1 : ℂ) + (y : ℂ) * I)) *
              (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) *
              cexp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) /
              ((-1 : ℂ) + (y : ℂ) * I)) := by
  obtain ⟨Cs, Bs, hCs, hBs, hζ_strip⟩ := exists_norm_riemannZeta_le_on_strip (-1 / 2) (3 / 2)
  obtain ⟨Cχ, hCχ, hχ_bd⟩ := exists_norm_chiFactor_le
  refine ⟨rexp (1 / 4) * (‖deriv zetaPoleFactor 1‖ + 4), by positivity, fun M hM t ht ↦ ?_⟩
  intro s
  set F : ℂ → ℂ := fun w ↦
    (riemannZeta (s + w)) ^ 2 * (M : ℂ) ^ w * cexp (w ^ 2) / w
  set H₁ : ℂ → ℂ := fun w ↦ headDiv M (s + w) * (M : ℂ) ^ w * cexp (w ^ 2)
  set H₂ : ℂ → ℂ := fun w ↦
    (chiFactor (s + w)) ^ 2 * headDiv M (1 - s - w) * (M : ℂ) ^ w * cexp (w ^ 2)
  obtain ⟨hint_pos, hint_neg, L₁, hL₁_bd, hmain⟩ :=
    zeta_sq_main_shift hCs hBs hζ_strip hM ht
  obtain ⟨hint_H1_pos, hshift1⟩ := zeta_sq_headDiv_shift hM t
  obtain ⟨hint_H2_neg, hshift2⟩ := zeta_sq_chi_headDiv_shift hCχ hχ_bd hM t
  change Integrable (fun y : ℝ ↦ F ((1 : ℂ) + (y : ℂ) * I)) at hint_pos
  change Integrable (fun y : ℝ ↦ F ((-1 : ℂ) + (y : ℂ) * I)) at hint_neg
  change (riemannZeta s) ^ 2 + L₁ =
    (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) * (∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I)) at hmain
  change Integrable
      (fun y : ℝ ↦ H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) at hint_H1_pos
  change (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₁ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
          ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) = headDiv M s at hshift1
  change Integrable
      (fun y : ℝ ↦ H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I)) at hint_H2_neg
  change (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₂ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) / (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) -
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I)) =
      (chiFactor s) ^ 2 * headDiv M (1 - s) at hshift2
  have hsplit_pos : ∫ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I) =
      (∫ y : ℝ, H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I)) +
      (∫ y : ℝ, tailDiv M (s + (1 : ℂ) + (y : ℂ) * I) * (M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
        cexp (((1 : ℂ) + (y : ℂ) * I) ^ 2) / ((1 : ℂ) + (y : ℂ) * I)) := by
    have hpt : ∀ y : ℝ, F ((1 : ℂ) + (y : ℂ) * I) -
        H₁ ((1 : ℂ) + (y : ℂ) * I) / ((1 : ℂ) + (y : ℂ) * I) =
        tailDiv M (s + (1 : ℂ) + (y : ℂ) * I) * (M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
          cexp (((1 : ℂ) + (y : ℂ) * I) ^ 2) / ((1 : ℂ) + (y : ℂ) * I) := fun y ↦ by
      dsimp only [F, H₁]
      have hre : 1 < (s + ((1 : ℂ) + (y : ℂ) * I)).re := by simp [s]
      rw [riemannZeta_sq_eq_headDiv_add_tailDiv M hre,
        show s + ((1 : ℂ) + (y : ℂ) * I) = s + (1 : ℂ) + (y : ℂ) * I by ring]
      ring
    have hsub := integral_sub hint_pos hint_H1_pos
    simp_rw [hpt] at hsub
    linear_combination -hsub
  have hsplit_neg : ∫ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I) =
      (∫ y : ℝ, H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I)) +
      (∫ y : ℝ, (chiFactor (s + (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
        tailDiv M (1 - s - ((-1 : ℂ) + (y : ℂ) * I)) *
        (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) * cexp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) /
        ((-1 : ℂ) + (y : ℂ) * I)) := by
    have hpt : ∀ y : ℝ, F ((-1 : ℂ) + (y : ℂ) * I) -
        H₂ ((-1 : ℂ) + (y : ℂ) * I) / ((-1 : ℂ) + (y : ℂ) * I) =
        (chiFactor (s + (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
          tailDiv M (1 - s - ((-1 : ℂ) + (y : ℂ) * I)) *
          (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) * cexp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) /
          ((-1 : ℂ) + (y : ℂ) * I) := fun y ↦ by
      dsimp only [F, H₂]
      set z : ℂ := s + ((-1 : ℂ) + (y : ℂ) * I)
      have hz_lt : z.re < 1 := by simp [z, s]; norm_num
      have hz_ne0 : z ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp [z, s] at this; norm_num at this
      have h1z_gt : 1 < (1 - z).re := by simp [z, s]; norm_num
      have h1z_eq : 1 - z = 1 - s - ((-1 : ℂ) + (y : ℂ) * I) := by simp [z]; ring
      rw [riemannZeta_eq_chiFactor_mul hz_lt hz_ne0, mul_pow,
        riemannZeta_sq_eq_headDiv_add_tailDiv M h1z_gt, h1z_eq,
        show z = s + (-1 : ℂ) + (y : ℂ) * I by simp [z]; ring]
      ring
    have hsub := integral_sub hint_neg hint_H2_neg
    simp_rw [hpt] at hsub
    linear_combination -hsub
  have h1' : (1 / (2 * (π : ℂ))) *
      (∫ y : ℝ, H₁ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
        ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) =
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, headDiv M (s + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
          (M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
          cexp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
          ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [H₁]
    rw [show s + ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) = s + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I by ring]
  have h2' : (1 / (2 * (π : ℂ))) *
      (∫ y : ℝ, H₂ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) =
      (1 / (2 * (π : ℂ))) *
        (∫ y : ℝ, (chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
          headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) *
          (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
          cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
          (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) := by
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only [H₂]
    rw [show s + (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) = s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I by ring]
  refine ⟨L₁, hL₁_bd, ?_⟩
  rw [hsplit_pos, hsplit_neg] at hmain
  linear_combination hmain + hshift1 + hshift2 + h1' - h2'

private lemma sq_integral_mul_le {f g : ℝ → ℝ} (hf : Integrable (fun y ↦ f y ^ 2))
    (hg : Integrable (fun y ↦ g y ^ 2)) (hfg : Integrable (fun y ↦ f y * g y)) :
    (∫ y : ℝ, f y * g y) ^ 2 ≤ (∫ y : ℝ, f y ^ 2) * (∫ y : ℝ, g y ^ 2) := by
  set A : ℝ := ∫ y : ℝ, f y ^ 2
  set B : ℝ := ∫ y : ℝ, f y * g y
  set C : ℝ := ∫ y : ℝ, g y ^ 2
  have hq : ∀ r : ℝ, 0 ≤ A * r ^ 2 + 2 * B * r + C := fun r ↦ by
    have h12 : Integrable (fun y ↦ f y ^ 2 * r ^ 2 + 2 * (f y * g y) * r) :=
      (hf.mul_const (r ^ 2)).add ((hfg.const_mul 2).mul_const r)
    have hfun : (fun y : ℝ ↦ (f y * r + g y) ^ 2) =
        fun y ↦ (f y ^ 2 * r ^ 2 + 2 * (f y * g y) * r) + g y ^ 2 :=
      funext fun y ↦ by ring
    have hnn : 0 ≤ ∫ y : ℝ, (f y * r + g y) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
    have heq : ∫ y : ℝ, (f y * r + g y) ^ 2 = A * r ^ 2 + 2 * B * r + C := by
      rw [hfun, integral_add h12 hg,
        integral_add (hf.mul_const _) ((hfg.const_mul 2).mul_const r),
        integral_mul_const, integral_mul_const, integral_const_mul]
    linarith
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  by_cases hA0 : A = 0
  · by_contra hgt; push Not at hgt
    rw [hA0, zero_mul] at hgt
    have hBne : B ≠ 0 := fun hB ↦ by rw [hB, zero_pow two_ne_zero] at hgt; exact lt_irrefl 0 hgt
    have hbad := hq (-(C + 1) / (2 * B))
    rw [hA0, zero_mul, zero_add] at hbad
    have hsimp : 2 * B * (-(C + 1) / (2 * B)) + C = -1 := by field_simp [hBne]; ring
    linarith
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    have hmin := hq (-B / A)
    have hval : A * (-B / A) ^ 2 + 2 * B * (-B / A) + C = (A * C - B ^ 2) / A := by
      field_simp [hA_pos.ne']; ring
    rw [hval, div_nonneg_iff] at hmin
    rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith

lemma integral_norm_integral_sq_le {a b A B m C_G : ℝ} (hA : 0 ≤ A)
    {K G : ℝ → ℝ → ℂ}
    (hK_meas : AEStronglyMeasurable (Function.uncurry K)
      ((volume.restrict (Set.Ioc a b)).prod volume))
    (hG_meas : AEStronglyMeasurable (Function.uncurry G)
      ((volume.restrict (Set.Ioc a b)).prod volume))
    (hK_meas_t : ∀ t ∈ Set.Ioc a b, AEStronglyMeasurable (K t) volume)
    (hG_meas_t : ∀ t ∈ Set.Ioc a b, AEStronglyMeasurable (G t) volume)
    (hK_bd : ∀ t ∈ Set.Ioc a b, ∀ y : ℝ,
      ‖K t y‖ ≤ A * (1 + |y|) ^ m * rexp (-(y ^ 2)))
    (hG_bd : ∀ t ∈ Set.Ioc a b, ∀ y : ℝ, ‖G t y‖ ≤ C_G)
    (hG_L2 : ∀ y : ℝ, ∫ t in Set.Ioc a b, ‖G t y‖ ^ 2 ≤ B) :
    IntegrableOn (fun t : ℝ ↦ ‖∫ y : ℝ, K t y * G t y‖ ^ 2) (Set.Ioc a b) ∧
    ∫ t in Set.Ioc a b, ‖∫ y : ℝ, K t y * G t y‖ ^ 2 ≤
      √π * A ^ 2 * (∫ y : ℝ, (1 + |y|) ^ (2 * m) * rexp (-(y ^ 2))) * B := by
  have hg0 : ∫ y : ℝ, (rexp (-(y ^ 2 / 2))) ^ 2 = √π := by
    have heq : (fun y : ℝ ↦ (rexp (-(y ^ 2 / 2))) ^ 2) = fun y ↦ rexp (-1 * y ^ 2) :=
      funext fun y ↦ by rw [sq, ← Real.exp_add]; congr 1; ring
    rw [heq, integral_gaussian (1 : ℝ), div_one]
  have hf_int : Integrable (fun y : ℝ ↦ (rexp (-(y ^ 2 / 2))) ^ 2) := by
    refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).congr
      (Eventually.of_forall fun y ↦ ?_)
    exact (show (rexp (-(y ^ 2 / 2))) ^ 2 = rexp (-1 * y ^ 2) by
      rw [sq, ← Real.exp_add]; congr 1; ring).symm
  have hprod_dom : Integrable (fun p : ℝ × ℝ ↦
      (1 + |p.2|) ^ (2 * m) * rexp (-(p.2 ^ 2)) * ‖G p.1 p.2‖ ^ 2)
      ((volume.restrict (Set.Ioc a b)).prod volume) := by
    have hconst_t : Integrable (fun _ : ℝ ↦ C_G ^ 2) (volume.restrict (Set.Ioc a b)) :=
      integrableOn_const (by simp)
    have hprod_mul := hconst_t.mul_prod (integrable_rpow_mul_exp_neg_sq (2 * m))
    refine hprod_mul.mono' ?_ ?_
    · have h1 : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ (1 + |p.2|) ^ (2 * m) * rexp (-(p.2 ^ 2)))
          ((volume.restrict (Set.Ioc a b)).prod volume) :=
        (Continuous.mul (Continuous.rpow_const (by fun_prop)
          fun p ↦ Or.inl (by linarith [abs_nonneg p.2])) (by fun_prop)).aestronglyMeasurable
      exact h1.mul ((hG_meas.norm).pow 2)
    · have hae : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Set.Ioc a b)).prod volume), p.1 ∈ Set.Ioc a b :=
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
      filter_upwards [hae] with p hp
      rw [Real.norm_of_nonneg (by positivity)]
      have hsq : ‖G p.1 p.2‖ ^ 2 ≤ C_G ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hG_bd p.1 hp p.2) 2
      have hnn : 0 ≤ (1 + |p.2|) ^ (2 * m) * rexp (-(p.2 ^ 2)) := by positivity
      calc (1 + |p.2|) ^ (2 * m) * rexp (-(p.2 ^ 2)) * ‖G p.1 p.2‖ ^ 2
          ≤ (1 + |p.2|) ^ (2 * m) * rexp (-(p.2 ^ 2)) * C_G ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hnn
        _ = C_G ^ 2 * ((1 + |p.2|) ^ (2 * m) * rexp (-(p.2 ^ 2))) := by ring
  have hpoint : ∀ t ∈ Set.Ioc a b,
      ‖∫ y : ℝ, K t y * G t y‖ ^ 2 ≤
        √π * A ^ 2 *
          ∫ y : ℝ, (1 + |y|) ^ (2 * m) * rexp (-(y ^ 2)) * ‖G t y‖ ^ 2 := fun t ht ↦ by
    set g : ℝ → ℝ := fun y ↦ A * (1 + |y|) ^ m * rexp (-(y ^ 2 / 2)) * ‖G t y‖
    have hg_sq_eq : ∀ y : ℝ, g y ^ 2 =
        A ^ 2 * ((1 + |y|) ^ (2 * m) * rexp (-(y ^ 2)) * ‖G t y‖ ^ 2) := fun y ↦ by
      dsimp only [g]
      have hpow : ((1 + |y|) ^ m) ^ 2 = (1 + |y|) ^ (2 * m) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; push_cast; ring_nf
      have hexp : (rexp (-(y ^ 2 / 2))) ^ 2 = rexp (-(y ^ 2)) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      calc (A * (1 + |y|) ^ m * rexp (-(y ^ 2 / 2)) * ‖G t y‖) ^ 2
          = A ^ 2 * ((1 + |y|) ^ m) ^ 2 * (rexp (-(y ^ 2 / 2))) ^ 2 * ‖G t y‖ ^ 2 := by ring
        _ = A ^ 2 * ((1 + |y|) ^ (2 * m) * rexp (-(y ^ 2)) * ‖G t y‖ ^ 2) := by
            rw [hpow, hexp]; ring
    have hg_int : Integrable (fun y : ℝ ↦ g y ^ 2) := by
      refine ((integrable_rpow_mul_exp_neg_sq (2 * m)).const_mul (A ^ 2 * C_G ^ 2)).mono' ?_
        (Eventually.of_forall fun y ↦ ?_)
      · simp_rw [hg_sq_eq]
        have hc : Continuous (fun y : ℝ ↦ (1 + |y|) ^ (2 * m) * rexp (-(y ^ 2))) :=
          Continuous.mul (Continuous.rpow_const (by fun_prop)
            fun y ↦ Or.inl (by linarith [abs_nonneg y])) (by fun_prop)
        exact ((hc.aestronglyMeasurable.mul ((hG_meas_t t ht).norm.pow 2)).const_mul _)
      · rw [Real.norm_of_nonneg (sq_nonneg _), hg_sq_eq]
        have hsq : ‖G t y‖ ^ 2 ≤ C_G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hG_bd t ht y) 2
        have hnn : 0 ≤ (1 + |y|) ^ (2 * m) * rexp (-(y ^ 2)) := by positivity
        calc A ^ 2 * ((1 + |y|) ^ (2 * m) * rexp (-(y ^ 2)) * ‖G t y‖ ^ 2)
            ≤ A ^ 2 * ((1 + |y|) ^ (2 * m) * rexp (-(y ^ 2)) * C_G ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hnn) (sq_nonneg A)
          _ = A ^ 2 * C_G ^ 2 * ((1 + |y|) ^ (2 * m) * rexp (-(y ^ 2))) := by ring
    have hfg_eq : ∀ y : ℝ, rexp (-(y ^ 2 / 2)) * g y =
        A * (1 + |y|) ^ m * rexp (-(y ^ 2)) * ‖G t y‖ := fun y ↦ by
      dsimp only [g]
      have hexp : rexp (-(y ^ 2 / 2)) * rexp (-(y ^ 2 / 2)) = rexp (-(y ^ 2)) := by
        rw [← Real.exp_add]; congr 1; ring
      calc rexp (-(y ^ 2 / 2)) * (A * (1 + |y|) ^ m * rexp (-(y ^ 2 / 2)) * ‖G t y‖)
          = A * (1 + |y|) ^ m * (rexp (-(y ^ 2 / 2)) * rexp (-(y ^ 2 / 2))) *
              ‖G t y‖ := by ring
        _ = _ := by rw [hexp]
    have hfg_int : Integrable (fun y : ℝ ↦ rexp (-(y ^ 2 / 2)) * g y) := by
      refine ((integrable_rpow_mul_exp_neg_sq m).const_mul (A * C_G)).mono' ?_
        (Eventually.of_forall fun y ↦ ?_)
      · simp_rw [hfg_eq]
        have hc : Continuous (fun y : ℝ ↦ A * (1 + |y|) ^ m * rexp (-(y ^ 2))) :=
          Continuous.mul (continuous_const.mul (Continuous.rpow_const (by fun_prop)
            fun y ↦ Or.inl (by linarith [abs_nonneg y]))) (by fun_prop)
        exact hc.aestronglyMeasurable.mul (hG_meas_t t ht).norm
      · rw [Real.norm_of_nonneg (by dsimp only [g]; positivity), hfg_eq]
        calc A * (1 + |y|) ^ m * rexp (-(y ^ 2)) * ‖G t y‖
            ≤ A * (1 + |y|) ^ m * rexp (-(y ^ 2)) * C_G :=
              mul_le_mul_of_nonneg_left (hG_bd t ht y) (by positivity)
          _ = A * C_G * ((1 + |y|) ^ m * rexp (-(y ^ 2))) := by ring
    have hKG_int : Integrable (fun y : ℝ ↦ K t y * G t y) := by
      refine hfg_int.mono' ((hK_meas_t t ht).mul (hG_meas_t t ht)) (Eventually.of_forall fun y ↦ ?_)
      rw [norm_mul, hfg_eq]
      exact mul_le_mul_of_nonneg_right (hK_bd t ht y) (norm_nonneg _)
    have hnorm_le : ‖∫ y : ℝ, K t y * G t y‖ ≤ ∫ y : ℝ, rexp (-(y ^ 2 / 2)) * g y := by
      refine (norm_integral_le_integral_norm _).trans
        (integral_mono hKG_int.norm hfg_int fun y ↦ ?_)
      rw [norm_mul, hfg_eq]
      exact mul_le_mul_of_nonneg_right (hK_bd t ht y) (norm_nonneg _)
    have hcs := sq_integral_mul_le hf_int hg_int hfg_int
    rw [hg0] at hcs
    simp_rw [hg_sq_eq, integral_const_mul] at hcs
    calc ‖∫ y : ℝ, K t y * G t y‖ ^ 2
        ≤ (∫ y : ℝ, rexp (-(y ^ 2 / 2)) * g y) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ ≤ √π * (A ^ 2 * ∫ y : ℝ,
            (1 + |y|) ^ (2 * m) * rexp (-(y ^ 2)) * ‖G t y‖ ^ 2) := hcs
      _ = √π * A ^ 2 *
            ∫ y : ℝ, (1 + |y|) ^ (2 * m) * rexp (-(y ^ 2)) * ‖G t y‖ ^ 2 := by ring
  have hrhs_int : IntegrableOn
      (fun t : ℝ ↦ √π * A ^ 2 *
        ∫ y : ℝ, (1 + |y|) ^ (2 * m) * rexp (-(y ^ 2)) * ‖G t y‖ ^ 2) (Set.Ioc a b) :=
    hprod_dom.integral_prod_left.const_mul _
  have hLHS_int : IntegrableOn (fun t : ℝ ↦ ‖∫ y : ℝ, K t y * G t y‖ ^ 2) (Set.Ioc a b) := by
    refine hrhs_int.mono' ?_ ?_
    · have hm_int : AEStronglyMeasurable (fun t : ℝ ↦ ∫ y : ℝ, K t y * G t y)
          (volume.restrict (Set.Ioc a b)) :=
        (hK_meas.mul hG_meas).integral_prod_right'
      exact hm_int.norm.pow 2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hpoint t ht
  refine ⟨hLHS_int, ?_⟩
  calc ∫ t in Set.Ioc a b, ‖∫ y : ℝ, K t y * G t y‖ ^ 2
      ≤ ∫ t in Set.Ioc a b, √π * A ^ 2 *
          ∫ y : ℝ, (1 + |y|) ^ (2 * m) * rexp (-(y ^ 2)) * ‖G t y‖ ^ 2 :=
        integral_mono_ae hLHS_int hrhs_int
          (ae_restrict_of_forall_mem measurableSet_Ioc hpoint)
    _ = √π * A ^ 2 *
          ∫ y : ℝ, ∫ t in Set.Ioc a b,
            (1 + |y|) ^ (2 * m) * rexp (-(y ^ 2)) * ‖G t y‖ ^ 2 := by
        rw [integral_const_mul, MeasureTheory.integral_integral_swap hprod_dom]
    _ = √π * A ^ 2 *
          ∫ y : ℝ, ((1 + |y|) ^ (2 * m) * rexp (-(y ^ 2))) *
            (∫ t in Set.Ioc a b, ‖G t y‖ ^ 2) := by
        congr 1; refine integral_congr_ae (Eventually.of_forall fun y ↦ integral_const_mul _ _)
    _ ≤ √π * A ^ 2 *
          ∫ y : ℝ, ((1 + |y|) ^ (2 * m) * rexp (-(y ^ 2))) * B := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hint_lhs : Integrable (fun y : ℝ ↦
            ((1 + |y|) ^ (2 * m) * rexp (-(y ^ 2))) *
              (∫ t in Set.Ioc a b, ‖G t y‖ ^ 2)) := by
          have h := hprod_dom.integral_prod_right
          exact h.congr (Eventually.of_forall fun y ↦ by dsimp only; exact integral_const_mul _ _)
        exact integral_mono hint_lhs ((integrable_rpow_mul_exp_neg_sq (2 * m)).mul_const B)
          fun y ↦ mul_le_mul_of_nonneg_left (hG_L2 y) (by positivity)
    _ = √π * A ^ 2 * (∫ y : ℝ, (1 + |y|) ^ (2 * m) * rexp (-(y ^ 2))) * B := by
        rw [integral_mul_const]; ring

private lemma norm_sum_seven_sq_le (z₁ z₂ z₃ z₄ z₅ z₆ z₇ : ℂ) :
    ‖z₁ + z₂ + z₃ + z₄ + z₅ + z₆ + z₇‖ ^ 2 ≤
      7 * (‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 + ‖z₃‖ ^ 2 + ‖z₄‖ ^ 2 + ‖z₅‖ ^ 2 + ‖z₆‖ ^ 2 + ‖z₇‖ ^ 2) := by
  have h1 : ‖z₁ + z₂ + z₃ + z₄ + z₅ + z₆ + z₇‖ ≤
      ‖z₁‖ + ‖z₂‖ + ‖z₃‖ + ‖z₄‖ + ‖z₅‖ + ‖z₆‖ + ‖z₇‖ := by
    have := norm_add_le (z₁ + z₂ + z₃ + z₄ + z₅ + z₆) z₇
    have := norm_add_le (z₁ + z₂ + z₃ + z₄ + z₅) z₆
    have := norm_add_le (z₁ + z₂ + z₃ + z₄) z₅
    have := norm_add_le (z₁ + z₂ + z₃) z₄
    have := norm_add_le (z₁ + z₂) z₃
    have := norm_add_le z₁ z₂
    linarith
  have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  refine h2.trans ?_
  nlinarith [sq_nonneg (‖z₁‖ - ‖z₂‖), sq_nonneg (‖z₁‖ - ‖z₃‖), sq_nonneg (‖z₁‖ - ‖z₄‖),
    sq_nonneg (‖z₁‖ - ‖z₅‖), sq_nonneg (‖z₁‖ - ‖z₆‖), sq_nonneg (‖z₁‖ - ‖z₇‖),
    sq_nonneg (‖z₂‖ - ‖z₃‖), sq_nonneg (‖z₂‖ - ‖z₄‖), sq_nonneg (‖z₂‖ - ‖z₅‖),
    sq_nonneg (‖z₂‖ - ‖z₆‖), sq_nonneg (‖z₂‖ - ‖z₇‖), sq_nonneg (‖z₃‖ - ‖z₄‖),
    sq_nonneg (‖z₃‖ - ‖z₅‖), sq_nonneg (‖z₃‖ - ‖z₆‖), sq_nonneg (‖z₃‖ - ‖z₇‖),
    sq_nonneg (‖z₄‖ - ‖z₅‖), sq_nonneg (‖z₄‖ - ‖z₆‖), sq_nonneg (‖z₄‖ - ‖z₇‖),
    sq_nonneg (‖z₅‖ - ‖z₆‖), sq_nonneg (‖z₅‖ - ‖z₇‖), sq_nonneg (‖z₆‖ - ‖z₇‖)]

private lemma norm_one_div_two_pi_le : ‖(1 : ℂ) / (2 * (π : ℂ))‖ ≤ 1 := by
  rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le]
  exact div_le_one_of_le₀ (by linarith [Real.two_le_pi]) (by positivity)

private lemma inv_norm_quarter_add_I_le (y : ℝ) :
    (‖((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I‖)⁻¹ ≤ 4 := by
  have h1 : (1 / 4 : ℝ) ≤ ‖((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
    have := Complex.abs_re_le_norm (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this; exact this
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

private lemma inv_norm_neg_quarter_add_I_le (y : ℝ) :
    (‖(-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I‖)⁻¹ ≤ 4 := by
  have h1 : (1 / 4 : ℝ) ≤ ‖(-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I‖ := by
    have := Complex.abs_re_le_norm ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero] at this
    rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] at this; exact this
  rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith

private lemma setIntegral_Ioc_le_interval_symm {a b T₂ : ℝ} (hT₂ : 0 ≤ T₂)
    (hsub : Set.Ioc a b ⊆ Set.Icc (-T₂) T₂) {f : ℝ → ℝ}
    (hfc : Continuous f) (hfnn : ∀ t, 0 ≤ f t) :
    ∫ t in Set.Ioc a b, f t ≤ ∫ t in (-T₂)..T₂, f t := by
  rw [intervalIntegral.integral_of_le (by linarith)]
  have h1 : ∫ t in Set.Ioc a b, f t ≤ ∫ t in Set.Icc (-T₂) T₂, f t :=
    setIntegral_mono_set (hfc.continuousOn.integrableOn_Icc)
      (Eventually.of_forall hfnn) (Eventually.of_forall fun t ht ↦ hsub ht)
  rwa [MeasureTheory.integral_Icc_eq_integral_Ioc] at h1

private lemma integral_norm_headDiv_shift_sq_le (M : ℕ) (σ ε v T : ℝ)
    (hε : |ε| = 1) (hT : 1 ≤ T) :
    ∫ t in (-T)..T, ‖headDiv M ((σ : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I)‖ ^ 2 ≤
      10 * (T + (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / (n : ℝ) ^ (2 * σ) := by
  rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
  · simp only [one_mul]
    have h := intervalIntegral.integral_comp_add_right
      (f := fun u : ℝ ↦ ‖headDiv M ((σ : ℂ) + (u : ℂ) * I)‖ ^ 2) v (a := -T) (b := T)
    rw [h]
    have hbd := PaperLib.RiemannZeta.integral_norm_headDiv_sq_le M σ (a := -T + v) (b := T + v)
      (by linarith)
    simpa only [show (T + v - (-T + v)) / 2 = T by ring] using hbd
  · have heq : (fun t : ℝ ↦ ‖headDiv M ((σ : ℂ) + ((-1 * (t + v) : ℝ) : ℂ) * I)‖ ^ 2) =
        fun t : ℝ ↦ ‖headDiv M ((σ : ℂ) + ((-v - t : ℝ) : ℂ) * I)‖ ^ 2 := by
      funext t; congr 2; push_cast; ring_nf
    rw [heq, intervalIntegral.integral_comp_sub_left
      (f := fun u : ℝ ↦ ‖headDiv M ((σ : ℂ) + (u : ℂ) * I)‖ ^ 2) (-v) (a := -T) (b := T)]
    have hbd := PaperLib.RiemannZeta.integral_norm_headDiv_sq_le M σ (a := -v - T) (b := -v - -T)
      (by linarith)
    simpa only [show (-v - -T - (-v - T)) / 2 = T by ring] using hbd

private lemma exists_integral_norm_tailDiv_shift_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (ε v T : ℝ), 1 ≤ M → |ε| = 1 → 1 ≤ T → T ≤ M →
      ∫ t in (-T)..T, ‖tailDiv M ((3 / 2 : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I)‖ ^ 2 ≤
        C * (1 + Real.log M) ^ 3 / (M : ℝ) := by
  set C₀ : ℝ := 2 * (2240 / (1 - (2 : ℝ) ^ (-((3 / 2 : ℝ) - 1))) ^ 5)
  have hθ_lt : (2 : ℝ) ^ (-((3 / 2 : ℝ) - 1)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hC₀ : 0 < C₀ := by
    dsimp only [C₀]
    exact mul_pos two_pos (div_pos (by norm_num) (pow_pos (sub_pos.mpr hθ_lt) 5))
  refine ⟨C₀, hC₀, fun M ε v T hM hε _hT hTM ↦ ?_⟩
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hint_le :
      ∫ t in (-T)..T, ‖tailDiv M ((3 / 2 : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I)‖ ^ 2 ≤
        (2240 / (1 - (2 : ℝ) ^ (-((3 / 2 : ℝ) - 1))) ^ 5) * (T + (M : ℝ)) *
          (1 + Real.log M) ^ 3 / (M : ℝ) ^ (2 * (3 / 2 : ℝ) - 1) := by
    rcases eq_or_eq_neg_of_abs_eq hε with rfl | rfl
    · simp only [one_mul]
      have h := intervalIntegral.integral_comp_add_right
        (f := fun u : ℝ ↦ ‖tailDiv M ((3 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2) v (a := -T) (b := T)
      rw [h]
      have hbd := PaperLib.RiemannZeta.integral_norm_tailDiv_sq_le hM (σ := 3 / 2) (by norm_num)
        (a := -T + v) (b := T + v) (by linarith)
      simpa only [Complex.ofReal_div, Complex.ofReal_ofNat,
        show (T + v - (-T + v)) / 2 = T by ring] using hbd
    · have heq : (fun t : ℝ ↦ ‖tailDiv M ((3 / 2 : ℂ) + ((-1 * (t + v) : ℝ) : ℂ) * I)‖ ^ 2) =
          fun t : ℝ ↦ ‖tailDiv M ((3 / 2 : ℂ) + ((-v - t : ℝ) : ℂ) * I)‖ ^ 2 := by
        funext t; congr 2; push_cast; ring_nf
      rw [heq, intervalIntegral.integral_comp_sub_left
        (f := fun u : ℝ ↦ ‖tailDiv M ((3 / 2 : ℂ) + (u : ℂ) * I)‖ ^ 2) (-v) (a := -T) (b := T)]
      have hbd := PaperLib.RiemannZeta.integral_norm_tailDiv_sq_le hM (σ := 3 / 2) (by norm_num)
        (a := -v - T) (b := -v - -T) (by linarith)
      simpa only [Complex.ofReal_div, Complex.ofReal_ofNat,
        show (-v - -T - (-v - T)) / 2 = T by ring] using hbd
  refine hint_le.trans ?_
  have hlogM : 0 ≤ Real.log M := Real.log_nonneg (Nat.one_le_cast.mpr hM)
  have hpow : (M : ℝ) ^ (2 * (3 / 2 : ℝ) - 1) = (M : ℝ) * (M : ℝ) := by
    rw [show 2 * (3 / 2 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, sq]
  rw [hpow]
  have hK_nn : 0 ≤ 2240 / (1 - (2 : ℝ) ^ (-((3 / 2 : ℝ) - 1))) ^ 5 := by positivity
  calc (2240 / (1 - (2 : ℝ) ^ (-((3 / 2 : ℝ) - 1))) ^ 5) * (T + (M : ℝ)) *
        (1 + Real.log M) ^ 3 / ((M : ℝ) * (M : ℝ))
      ≤ (2240 / (1 - (2 : ℝ) ^ (-((3 / 2 : ℝ) - 1))) ^ 5) * (2 * (M : ℝ)) *
          (1 + Real.log M) ^ 3 / ((M : ℝ) * (M : ℝ)) := by
        gcongr; linarith
    _ = C₀ * (1 + Real.log M) ^ 3 / (M : ℝ) := by
        dsimp only [C₀]; field_simp [hMpos.ne']

private noncomputable def dyadicJ1 (M : ℕ) (t : ℝ) : ℂ :=
  ∫ y : ℝ,
    ((1 / (2 * (π : ℂ))) * ((M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
      cexp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
      ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))) *
    headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)

private noncomputable def dyadicJ2 (M : ℕ) (t : ℝ) : ℂ :=
  ∫ y : ℝ,
    ((1 / (2 * (π : ℂ))) * ((M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
      cexp (((1 : ℂ) + (y : ℂ) * I) ^ 2) / ((1 : ℂ) + (y : ℂ) * I))) *
    tailDiv M ((1 / 2 : ℂ) + (t : ℂ) * I + (1 : ℂ) + (y : ℂ) * I)

private noncomputable def dyadicJ3a (M : ℕ) (T₁ t : ℝ) : ℂ :=
  ∫ y : ℝ,
    (if |y| ≤ T₁ / 2 then
      (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
        ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    else 0) *
    headDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))

private noncomputable def dyadicJ3b (M : ℕ) (T₁ t : ℝ) : ℂ :=
  ∫ y : ℝ,
    (if T₁ / 2 < |y| then
      (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
        ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    else 0) *
    headDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))

private noncomputable def dyadicJ4 (M : ℕ) (t : ℝ) : ℂ :=
  ∫ y : ℝ,
    ((1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
      (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
      (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) *
      cexp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) / ((-1 : ℂ) + (y : ℂ) * I))) *
    tailDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - ((-1 : ℂ) + (y : ℂ) * I))

-- Estimate the terms of the decomposition separately in each dyadic band.
private lemma dyadic_J1_L2_le {T₁ a b : ℝ} {M : ℕ} (hT₁ : 2 ≤ T₁)
    (hM1 : 1 ≤ M) (hM_le_T₁ : (M : ℝ) ≤ 4 * T₁)
    (hsub : Set.Ioc a b ⊆ Set.Icc (-(2 * T₁)) (2 * T₁))
    (hlog3 : (1 + Real.log M) ^ 3 ≤ 432 * (Real.log T₁) ^ 4) :
    IntegrableOn (fun t : ℝ ↦ ‖dyadicJ1 M t‖ ^ 2) (Set.Ioc a b) ∧
    ∫ t in Set.Ioc a b, ‖dyadicJ1 M t‖ ^ 2 ≤
      (√π * (16 * rexp (1 / 16) ^ 2) *
        (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * rexp (-(y ^ 2))) * (120 * 432)) *
        T₁ * (Real.log T₁) ^ 4 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM1)]
  set K₁ : ℝ → ℝ → ℂ := fun _ y ↦
    (1 / (2 * (π : ℂ))) * ((M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
      cexp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
      ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
  set G₁ : ℝ → ℝ → ℂ := fun t y ↦
    headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)
  have hK1_cont : Continuous (Function.uncurry K₁) :=
    continuous_iff_continuousAt.mpr fun p ↦ by
      have hne : (-(1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this
      have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ (M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (q.2 : ℂ) * I)) p :=
        (Continuous.const_cpow (by fun_prop) (Or.inl hM_ne)).continuousAt
      have h2 : ContinuousAt
          (fun q : ℝ × ℝ ↦ cexp (((-(1 / 4 : ℝ) : ℂ) + (q.2 : ℂ) * I) ^ 2)) p := by
        fun_prop
      exact continuousAt_const.mul ((h1.mul h2).div (by fun_prop) hne)
  have hG1_cont : Continuous (Function.uncurry G₁) :=
    (differentiable_headDiv M).continuous.comp (by fun_prop)
  have hpair := integral_norm_integral_sq_le (a := a) (b := b)
    (A := 4 * rexp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ)))
    (B := 120 * T₁ * √M * (1 + Real.log M) ^ 3) (m := 0)
    (C_G := (M : ℝ) * (1 + Real.log M)) (K := K₁) (G := G₁) (by positivity)
    hK1_cont.aestronglyMeasurable hG1_cont.aestronglyMeasurable
    (fun t _ ↦ (hK1_cont.comp ((continuous_const (y := t)).prodMk continuous_id)
      ).aestronglyMeasurable)
    (fun _ _ ↦ (hG1_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun _ _ y ↦ by
      dsimp only [K₁]; rw [Real.rpow_zero, mul_one, norm_mul]
      refine (mul_le_mul norm_one_div_two_pi_le ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [norm_div, norm_mul, div_eq_mul_inv]
      have hMw : ‖(M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ = (M : ℝ) ^ (-(1 / 4 : ℝ)) := by
        rw [norm_nat_cpow_eq hM1]; simp
      have hexp : ‖cexp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2)‖ =
          rexp (1 / 16) * rexp (-(y ^ 2)) := by
        have hre : (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2).re = 1 / 16 + -(y ^ 2) := by
          simp [sq, Complex.mul_re]; ring
        rw [Complex.norm_exp, hre, Real.exp_add]
      have hinv := inv_norm_neg_quarter_add_I_le y
      rw [hMw, hexp]
      calc (M : ℝ) ^ (-(1 / 4 : ℝ)) * (rexp (1 / 16) * rexp (-(y ^ 2))) *
            (‖(-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I‖)⁻¹
          ≤ (M : ℝ) ^ (-(1 / 4 : ℝ)) * (rexp (1 / 16) * rexp (-(y ^ 2))) * 4 := by gcongr
        _ = 4 * rexp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ)) * rexp (-(y ^ 2)) := by ring)
    (fun _ _ _ ↦ by dsimp only [G₁]; exact norm_headDiv_le_of_re_nonneg hM1 (by simp; norm_num))
    (fun y ↦ by
      have h1 := setIntegral_Ioc_le_interval_symm (f := fun t : ℝ ↦ ‖G₁ t y‖ ^ 2) (by linarith)
        hsub ((hG1_cont.comp (continuous_id.prodMk continuous_const)).norm.pow 2)
        (fun _ ↦ sq_nonneg _)
      have h2 := integral_norm_headDiv_shift_sq_le M (1 / 4) 1 y (2 * T₁) (by norm_num)
        (by linarith)
      have heq : ∀ t : ℝ, G₁ t y =
          headDiv M (((1 / 4 : ℝ) : ℂ) + (((1 : ℝ) * (t + y) : ℝ) : ℂ) * I) := fun t ↦ by
        dsimp only [G₁]; congr 1; push_cast; ring
      simp_rw [← heq] at h2
      have hsum_eq : ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / (n : ℝ) ^ (2 * (1 / 4 : ℝ)) =
          ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / √n :=
        sum_congr rfl fun n _ ↦ by
          rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      rw [hsum_eq] at h2
      refine h1.trans (h2.trans ?_)
      calc 10 * (2 * T₁ + (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / √n
          ≤ 10 * (6 * T₁) * (2 * √M * (1 + Real.log M) ^ 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
              (sum_divCount_sq_div_sqrt_le M hM1) (sum_nonneg fun _ _ ↦ by positivity)
              (by positivity)
        _ = 120 * T₁ * √M * (1 + Real.log M) ^ 3 := by ring)
  refine ⟨hpair.1, hpair.2.trans ?_⟩
  have hpowM : ((M : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * √M = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_pos.le,
      ← Real.rpow_add hM_pos]
    norm_num
  have hI0_nn : 0 ≤ ∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * rexp (-(y ^ 2)) :=
    integral_nonneg fun _ ↦ by positivity
  rw [show (2 : ℝ) * 0 = 0 by norm_num]
  calc √π * (4 * rexp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 *
        (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * rexp (-(y ^ 2))) *
        (120 * T₁ * √M * (1 + Real.log M) ^ 3)
      = √π * (16 * rexp (1 / 16) ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * rexp (-(y ^ 2))) *
          (((M : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * √M) *
          (120 * T₁ * (1 + Real.log M) ^ 3) := by ring
    _ = √π * (16 * rexp (1 / 16) ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * rexp (-(y ^ 2))) *
          (120 * T₁ * (1 + Real.log M) ^ 3) := by rw [hpowM, mul_one]
    _ ≤ √π * (16 * rexp (1 / 16) ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * rexp (-(y ^ 2))) *
          (120 * T₁ * (432 * (Real.log T₁) ^ 4)) := by gcongr
    _ = _ := by ring

private lemma dyadic_J2_L2_le {C_tail T₁ a b : ℝ} {M : ℕ} (hC_tail : 0 < C_tail)
    (htail_L2 : ∀ (M : ℕ) (ε v T : ℝ), 1 ≤ M → |ε| = 1 → 1 ≤ T → T ≤ (M : ℝ) →
      ∫ t in (-T)..T, ‖tailDiv M ((3 / 2 : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I)‖ ^ 2 ≤
        C_tail * (1 + Real.log M) ^ 3 / (M : ℝ))
    (hT₁ : 2 ≤ T₁) (hM1 : 1 ≤ M) (hT₁_le_M : 2 * T₁ ≤ (M : ℝ)) (hM_le_T₁ : (M : ℝ) ≤ 4 * T₁)
    (hsub : Set.Ioc a b ⊆ Set.Icc (-(2 * T₁)) (2 * T₁))
    (hlog3 : (1 + Real.log M) ^ 3 ≤ 432 * (Real.log T₁) ^ 4) :
    IntegrableOn (fun t : ℝ ↦ ‖dyadicJ2 M t‖ ^ 2) (Set.Ioc a b) ∧
    ∫ t in Set.Ioc a b, ‖dyadicJ2 M t‖ ^ 2 ≤
      (√π * (rexp 1) ^ 2 *
        (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * rexp (-(y ^ 2))) * (4 * 432 * C_tail)) *
        T₁ * (Real.log T₁) ^ 4 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM1)]
  set K₂ : ℝ → ℝ → ℂ := fun _ y ↦
    (1 / (2 * (π : ℂ))) * ((M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
      cexp (((1 : ℂ) + (y : ℂ) * I) ^ 2) / ((1 : ℂ) + (y : ℂ) * I))
  set G₂ : ℝ → ℝ → ℂ := fun t y ↦
    tailDiv M ((1 / 2 : ℂ) + (t : ℂ) * I + (1 : ℂ) + (y : ℂ) * I)
  set C_t32 : ℝ := ∑' n : ℕ, (divCount n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  have hK2_cont : Continuous (Function.uncurry K₂) :=
    continuous_iff_continuousAt.mpr fun p ↦ by
      have hne : (1 : ℂ) + (p.2 : ℂ) * I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this
      have h1 : ContinuousAt (fun q : ℝ × ℝ ↦ (M : ℂ) ^ ((1 : ℂ) + (q.2 : ℂ) * I)) p :=
        (Continuous.const_cpow (by fun_prop) (Or.inl hM_ne)).continuousAt
      have h2 : ContinuousAt
          (fun q : ℝ × ℝ ↦ cexp (((1 : ℂ) + (q.2 : ℂ) * I) ^ 2)) p := by fun_prop
      exact continuousAt_const.mul ((h1.mul h2).div (by fun_prop) hne)
  have hG2_cont : Continuous (Function.uncurry G₂) := by
    have heq : Function.uncurry G₂ = fun p : ℝ × ℝ ↦
        (riemannZeta ((1 / 2 : ℂ) + (p.1 : ℂ) * I + (1 : ℂ) + (p.2 : ℂ) * I)) ^ 2 -
          headDiv M ((1 / 2 : ℂ) + (p.1 : ℂ) * I + (1 : ℂ) + (p.2 : ℂ) * I) := funext fun p ↦ by
      dsimp only [Function.uncurry, G₂]
      have hre : 1 < ((1 / 2 : ℂ) + (p.1 : ℂ) * I + (1 : ℂ) + (p.2 : ℂ) * I).re := by simp
      linear_combination -(riemannZeta_sq_eq_headDiv_add_tailDiv M hre)
    rw [heq]
    have hζ : Continuous (fun p : ℝ × ℝ ↦
        riemannZeta ((1 / 2 : ℂ) + (p.1 : ℂ) * I + (1 : ℂ) + (p.2 : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun p ↦ by
        have hne : (1 / 2 : ℂ) + (p.1 : ℂ) * I + (1 : ℂ) + (p.2 : ℂ) * I ≠ 1 := fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this
        exact ContinuousAt.comp (g := riemannZeta)
          (f := fun q : ℝ × ℝ ↦ (1 / 2 : ℂ) + (q.1 : ℂ) * I + (1 : ℂ) + (q.2 : ℂ) * I)
          (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)
    exact (hζ.pow 2).sub ((differentiable_headDiv M).continuous.comp (by fun_prop))
  have hpair := integral_norm_integral_sq_le (a := a) (b := b)
    (A := (M : ℝ) * rexp 1) (B := C_tail * (1 + Real.log M) ^ 3 / (M : ℝ)) (m := 0)
    (C_G := C_t32) (K := K₂) (G := G₂) (by positivity)
    hK2_cont.aestronglyMeasurable hG2_cont.aestronglyMeasurable
    (fun t _ ↦ (hK2_cont.comp ((continuous_const (y := t)).prodMk continuous_id)
      ).aestronglyMeasurable)
    (fun _ _ ↦ (hG2_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun _ _ y ↦ by
      dsimp only [K₂]; rw [Real.rpow_zero, mul_one, norm_mul]
      refine (mul_le_mul norm_one_div_two_pi_le ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [norm_div, norm_mul]
      have hMw : ‖(M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I)‖ = (M : ℝ) := by
        rw [norm_nat_cpow_eq hM1, show ((1 : ℂ) + (y : ℂ) * I).re = 1 by simp, Real.rpow_one]
      have hexp : ‖cexp (((1 : ℂ) + (y : ℂ) * I) ^ 2)‖ =
          rexp 1 * rexp (-(y ^ 2)) := by
        have hre : (((1 : ℂ) + (y : ℂ) * I) ^ 2).re = 1 + -(y ^ 2) := by
          simp [sq, Complex.mul_re]; ring
        rw [Complex.norm_exp, hre, Real.exp_add]
      have hden : 1 ≤ ‖(1 : ℂ) + (y : ℂ) * I‖ := by
        simpa using Complex.abs_re_le_norm ((1 : ℂ) + (y : ℂ) * I)
      rw [hMw, hexp]
      exact (div_le_self (by positivity) hden).trans_eq (by ring))
    (fun _ _ _ ↦ by dsimp only [G₂]; exact norm_tailDiv_le M (by norm_num) (by simp; norm_num))
    (fun y ↦ by
      have h1 := setIntegral_Ioc_le_interval_symm (f := fun t : ℝ ↦ ‖G₂ t y‖ ^ 2) (by linarith)
        hsub ((hG2_cont.comp (continuous_id.prodMk continuous_const)).norm.pow 2)
        (fun _ ↦ sq_nonneg _)
      have h2 := htail_L2 M 1 y (2 * T₁) hM1 (by norm_num) (by linarith) hT₁_le_M
      have heq : ∀ t : ℝ, G₂ t y =
          tailDiv M ((3 / 2 : ℂ) + (((1 : ℝ) * (t + y) : ℝ) : ℂ) * I) := fun t ↦ by
        dsimp only [G₂]; congr 1; push_cast; ring
      simp_rw [← heq] at h2
      exact h1.trans h2)
  refine ⟨hpair.1, hpair.2.trans ?_⟩
  have hI0_nn : 0 ≤ ∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * rexp (-(y ^ 2)) :=
    integral_nonneg fun _ ↦ by positivity
  rw [show (2 : ℝ) * 0 = 0 by norm_num]
  calc √π * ((M : ℝ) * rexp 1) ^ 2 *
        (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * rexp (-(y ^ 2))) *
        (C_tail * (1 + Real.log M) ^ 3 / (M : ℝ))
      = √π * (rexp 1) ^ 2 *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * rexp (-(y ^ 2))) *
          C_tail * (M : ℝ) * (1 + Real.log M) ^ 3 := by
        field_simp [hM_pos.ne']
    _ ≤ √π * (rexp 1) ^ 2 *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * rexp (-(y ^ 2))) *
          C_tail * (4 * T₁) * (432 * (Real.log T₁) ^ 4) := by gcongr
    _ = _ := by ring

private lemma continuous_K3_base {M : ℕ} (hM1 : 1 ≤ M) :
    Continuous (fun p : ℝ × ℝ ↦
      (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (p.1 : ℂ) * I +
        ((1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I) *
        cexp ((((1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I))) := by
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
  have hmem : (1 / 2 : ℂ) + (p.1 : ℂ) * I + ((1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I ∈
      {z : ℂ | z.re < 1} := by simp; norm_num
  have hne : ((1 / 4 : ℝ) : ℂ) + (p.2 : ℂ) * I ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.re h0; simp at this
  have h1 := (ContinuousAt.comp (g := chiFactor)
    (f := fun q : ℝ × ℝ ↦ (1 / 2 : ℂ) + (q.1 : ℂ) * I + ((1 / 4 : ℝ) : ℂ) + (q.2 : ℂ) * I)
    ((differentiableOn_chiFactor _ hmem).differentiableAt (hopen.mem_nhds hmem)).continuousAt
    (by fun_prop)).pow 2
  have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (q.2 : ℂ) * I)) p :=
    (Continuous.const_cpow (by fun_prop) (Or.inl hM_ne)).continuousAt
  have h3 : ContinuousAt
      (fun q : ℝ × ℝ ↦ cexp ((((1 / 4 : ℝ) : ℂ) + (q.2 : ℂ) * I) ^ 2)) p := by fun_prop
  exact continuousAt_const.mul (((h1.mul h2).mul h3).div (by fun_prop) hne)

private lemma dyadic_J3a_kernel_le {Cχ T₁ t y : ℝ} {M : ℕ} (hCχ : 0 < Cχ)
    (hχ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    (hM1 : 1 ≤ M) (hM_le_T₁ : (M : ℝ) ≤ 4 * T₁) (ht_ge : T₁ ≤ |t|) :
    ‖if |y| ≤ T₁ / 2 then
      (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
        ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    else 0‖ ≤
      16 * Cχ ^ 2 * rexp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ)) *
        (1 + |y|) ^ (0 : ℝ) * rexp (-(y ^ 2)) := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  rw [Real.rpow_zero, mul_one]; split_ifs with hy
  · set z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I
    have hzim : T₁ / 2 ≤ |z.im| := by
      rw [show z.im = t + y by simp [z]]
      have := abs_add_le (t + y) (-y); rw [show t + y + -y = t by ring, abs_neg] at this
      linarith
    have h1z : (M : ℝ) / 8 ≤ 1 + |z.im| := by linarith
    have hchi_le : ‖(chiFactor z) ^ 2‖ ≤ 4 * Cχ ^ 2 / √M := by
      rw [norm_pow]
      have h := hχ_bd z (by simp [z]; norm_num) (by simp [z]; norm_num)
      rw [show (1 / 2 : ℝ) - z.re = -(1 / 4 : ℝ) by simp [z]] at h
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h 2
      rw [mul_pow, ← Real.rpow_natCast ((1 + |z.im|) ^ _), ← Real.rpow_mul (by positivity),
        show -(1 / 4 : ℝ) * (2 : ℕ) = -(1 / 2 : ℝ) by norm_num,
        Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow] at hsq
      have hinv_z : (√(1 + |z.im|))⁻¹ ≤ (√((M : ℝ) / 8))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt h1z)
      have hsq8 : (√((M : ℝ) / 8))⁻¹ ≤ 4 / √M := by
        rw [Real.sqrt_div hM_pos.le, inv_div]
        have h8 : √8 ≤ 4 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
        exact div_le_div_of_nonneg_right h8 (Real.sqrt_nonneg _)
      calc ‖chiFactor z‖ ^ 2 ≤ Cχ ^ 2 * (√(1 + |z.im|))⁻¹ := hsq
        _ ≤ Cχ ^ 2 * (4 / √M) :=
            mul_le_mul_of_nonneg_left (hinv_z.trans hsq8) (sq_nonneg Cχ)
        _ = 4 * Cχ ^ 2 / √M := by ring
    have hMw : ‖(M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ = (M : ℝ) ^ (1 / 4 : ℝ) := by
      rw [norm_nat_cpow_eq hM1]; simp
    have hexp : ‖cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2)‖ =
        rexp (1 / 16) * rexp (-(y ^ 2)) := by
      have hre : ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2).re = 1 / 16 + -(y ^ 2) := by
        simp [sq, Complex.mul_re]; ring
      rw [Complex.norm_exp, hre, Real.exp_add]
    have hinv := inv_norm_quarter_add_I_le y
    have hM_comb : (M : ℝ) ^ (1 / 4 : ℝ) / √M = (M : ℝ) ^ (-(1 / 4 : ℝ)) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_sub hM_pos]; norm_num
    rw [norm_mul]
    refine (mul_le_mul norm_one_div_two_pi_le ?_ (norm_nonneg _) zero_le_one).trans_eq
      (one_mul _)
    rw [norm_div, norm_mul, norm_mul, hMw, hexp, div_eq_mul_inv]
    have h1 : ‖(chiFactor z) ^ 2‖ * (M : ℝ) ^ (1 / 4 : ℝ) *
        (rexp (1 / 16) * rexp (-(y ^ 2))) ≤
        (4 * Cχ ^ 2 / √M) * (M : ℝ) ^ (1 / 4 : ℝ) *
        (rexp (1 / 16) * rexp (-(y ^ 2))) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hchi_le (by positivity)) (by positivity)
    calc ‖(chiFactor z) ^ 2‖ * (M : ℝ) ^ (1 / 4 : ℝ) *
          (rexp (1 / 16) * rexp (-(y ^ 2))) *
          (‖((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I‖)⁻¹
        ≤ (4 * Cχ ^ 2 / √M) * (M : ℝ) ^ (1 / 4 : ℝ) *
            (rexp (1 / 16) * rexp (-(y ^ 2))) * 4 :=
          mul_le_mul h1 hinv (by positivity) (by positivity)
      _ = 16 * Cχ ^ 2 * rexp (1 / 16) * ((M : ℝ) ^ (1 / 4 : ℝ) / √M) *
            rexp (-(y ^ 2)) := by ring
      _ = 16 * Cχ ^ 2 * rexp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ)) *
            rexp (-(y ^ 2)) := by rw [hM_comb]
  · rw [norm_zero]; positivity

private lemma dyadic_J3a_L2_le {Cχ T₁ a b : ℝ} {M : ℕ} (hCχ : 0 < Cχ)
    (hχ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    (hT₁ : 2 ≤ T₁) (hM1 : 1 ≤ M) (hM_le_T₁ : (M : ℝ) ≤ 4 * T₁)
    (hshell : ∀ t ∈ Set.Ioc a b, T₁ ≤ |t| ∧ |t| ≤ 2 * T₁)
    (hlog3 : (1 + Real.log M) ^ 3 ≤ 432 * (Real.log T₁) ^ 4) :
    IntegrableOn (fun t : ℝ ↦ ‖dyadicJ3a M T₁ t‖ ^ 2) (Set.Ioc a b) ∧
    ∫ t in Set.Ioc a b, ‖dyadicJ3a M T₁ t‖ ^ 2 ≤
      (√π * (256 * Cχ ^ 4 * rexp (1 / 16) ^ 2) *
        (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * rexp (-(y ^ 2))) * (120 * 432)) *
        T₁ * (Real.log T₁) ^ 4 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM1)]
  have hsub : Set.Ioc a b ⊆ Set.Icc (-(2 * T₁)) (2 * T₁) := fun t ht ↦ abs_le.mp (hshell t ht).2
  set K₃a : ℝ → ℝ → ℂ := fun t y ↦
    if |y| ≤ T₁ / 2 then
      (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
        ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    else 0
  set G₃ : ℝ → ℝ → ℂ := fun t y ↦
    headDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
  have hK3_base := continuous_K3_base hM1
  have hG3_cont : Continuous (Function.uncurry G₃) :=
    (differentiable_headDiv M).continuous.comp (by fun_prop)
  have hm_prod : MeasurableSet {p : ℝ × ℝ | |p.2| ≤ T₁ / 2} :=
    measurableSet_le (continuous_abs.comp continuous_snd).measurable measurable_const
  have hK3a_meas : AEStronglyMeasurable (Function.uncurry K₃a)
      ((volume.restrict (Set.Ioc a b)).prod volume) :=
    (hK3_base.aestronglyMeasurable.indicator hm_prod).congr (Eventually.of_forall fun _ ↦ rfl)
  have hK3a_meas_t : ∀ t ∈ Set.Ioc a b, AEStronglyMeasurable (K₃a t) volume := fun t _ ↦ by
    have hm : MeasurableSet {y : ℝ | |y| ≤ T₁ / 2} :=
      measurableSet_le continuous_abs.measurable measurable_const
    exact ((hK3_base.comp (continuous_const.prodMk continuous_id)
      ).aestronglyMeasurable.indicator hm).congr (Eventually.of_forall fun _ ↦ rfl)
  have hpair := integral_norm_integral_sq_le (a := a) (b := b)
    (A := 16 * Cχ ^ 2 * rexp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ)))
    (B := 120 * T₁ * √M * (1 + Real.log M) ^ 3) (m := 0)
    (C_G := (M : ℝ) * (1 + Real.log M)) (K := K₃a) (G := G₃) (by positivity)
    hK3a_meas hG3_cont.aestronglyMeasurable hK3a_meas_t
    (fun _ _ ↦ (hG3_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun t ht y ↦ dyadic_J3a_kernel_le hCχ hχ_bd hM1 hM_le_T₁ (hshell t ht).1)
    (fun _ _ _ ↦ by dsimp only [G₃]; exact norm_headDiv_le_of_re_nonneg hM1 (by simp; norm_num))
    (fun y ↦ by
      have h1 := setIntegral_Ioc_le_interval_symm (f := fun t : ℝ ↦ ‖G₃ t y‖ ^ 2) (by linarith)
        hsub ((hG3_cont.comp (continuous_id.prodMk continuous_const)).norm.pow 2)
        (fun _ ↦ sq_nonneg _)
      have h2 := integral_norm_headDiv_shift_sq_le M (1 / 4) (-1) y (2 * T₁) (by norm_num)
        (by linarith)
      have heq : ∀ t : ℝ, G₃ t y =
          headDiv M (((1 / 4 : ℝ) : ℂ) + (((-1 : ℝ) * (t + y) : ℝ) : ℂ) * I) := fun t ↦ by
        dsimp only [G₃]; congr 1; push_cast; ring
      simp_rw [← heq] at h2
      have hsum_eq : ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / (n : ℝ) ^ (2 * (1 / 4 : ℝ)) =
          ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / √n :=
        sum_congr rfl fun n _ ↦ by
          rw [show 2 * (1 / 4 : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
      rw [hsum_eq] at h2
      refine h1.trans (h2.trans ?_)
      calc 10 * (2 * T₁ + (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / √n
          ≤ 10 * (6 * T₁) * (2 * √M * (1 + Real.log M) ^ 3) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by norm_num))
              (sum_divCount_sq_div_sqrt_le M hM1) (sum_nonneg fun _ _ ↦ by positivity)
              (by positivity)
        _ = 120 * T₁ * √M * (1 + Real.log M) ^ 3 := by ring)
  refine ⟨hpair.1, hpair.2.trans ?_⟩
  have hpowM : ((M : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * √M = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_pos.le,
      ← Real.rpow_add hM_pos]
    norm_num
  have hI0_nn : 0 ≤ ∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * rexp (-(y ^ 2)) :=
    integral_nonneg fun _ ↦ by positivity
  rw [show (2 : ℝ) * 0 = 0 by norm_num]
  calc √π * (16 * Cχ ^ 2 * rexp (1 / 16) * (M : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 *
        (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * rexp (-(y ^ 2))) *
        (120 * T₁ * √M * (1 + Real.log M) ^ 3)
      = √π * (256 * Cχ ^ 4 * rexp (1 / 16) ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * rexp (-(y ^ 2))) *
          (((M : ℝ) ^ (-(1 / 4 : ℝ))) ^ 2 * √M) *
          (120 * T₁ * (1 + Real.log M) ^ 3) := by ring
    _ = √π * (256 * Cχ ^ 4 * rexp (1 / 16) ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * rexp (-(y ^ 2))) *
          (120 * T₁ * (1 + Real.log M) ^ 3) := by rw [hpowM, mul_one]
    _ ≤ √π * (256 * Cχ ^ 4 * rexp (1 / 16) ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * rexp (-(y ^ 2))) *
          (120 * T₁ * (432 * (Real.log T₁) ^ 4)) := by gcongr
    _ = _ := by ring

private lemma dyadic_J3b_term_le {Cχ T₁ t y : ℝ} {M : ℕ} (hCχ : 0 < Cχ)
    (hχ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    (hT₁ : 2 ≤ T₁) (hM1 : 1 ≤ M) (hM_le_T₁ : (M : ℝ) ≤ 4 * T₁)
    (hlogM_le : 1 + Real.log M ≤ 6 * Real.log T₁) :
    ‖(if T₁ / 2 < |y| then
      (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
        ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    else 0) *
      headDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
      (4 * Cχ ^ 2 * rexp (1 / 16) * 192 * 128) * rexp (-(1 / 2) * y ^ 2) := by
  split_ifs with hy
  · set z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I
    have hchi_le : ‖(chiFactor z) ^ 2‖ ≤ Cχ ^ 2 := by
      rw [norm_pow]
      have h := hχ_bd z (by simp [z]; norm_num) (by simp [z]; norm_num)
      rw [show (1 / 2 : ℝ) - z.re = -(1 / 4 : ℝ) by simp [z]] at h
      exact pow_le_pow_left₀ (norm_nonneg _) (h.trans (mul_le_of_le_one_right hCχ.le
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg z.im])
          (by norm_num)))) 2
    have hMw : ‖(M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 4 * T₁ := by
      rw [norm_nat_cpow_eq hM1, show (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I).re = 1 / 4 by simp]
      exact ((Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM1)
        (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)).trans hM_le_T₁
    have hhead : ‖headDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) -
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤ 48 * T₁ ^ 2 := by
      have hlogT : Real.log T₁ ≤ T₁ := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < T₁); linarith
      have h1 : 1 + Real.log M ≤ 12 * T₁ := by linarith
      exact (norm_headDiv_le_of_re_nonneg hM1 (by simp; norm_num)).trans (by nlinarith)
    have hexp_y : ‖cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2)‖ ≤
        rexp (1 / 16) * rexp (-(T₁ ^ 2 / 8)) * rexp (-(1 / 2) * y ^ 2) := by
      have hre : ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2).re = 1 / 16 - y ^ 2 := by
        simp [sq, Complex.mul_re]; ring
      rw [Complex.norm_exp, hre, ← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hy2 : (T₁ / 2) ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (by linarith) hy.le 2
      rw [sq_abs] at hy2; nlinarith
    have hinv := inv_norm_quarter_add_I_le y
    have hT3exp : T₁ ^ 3 * rexp (-(T₁ ^ 2 / 8)) ≤ 128 := by
      have h1 := Real.pow_div_factorial_le_exp (T₁ ^ 2 / 8) (by positivity) 2
      norm_num [Nat.factorial] at h1
      have h2 : T₁ ^ 4 / 128 ≤ rexp (T₁ ^ 2 / 8) := by nlinarith
      have h3 : T₁ ^ 3 ≤ T₁ ^ 4 := by nlinarith
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
      linarith
    rw [norm_mul, norm_mul]
    have hfac : ‖(1 : ℂ) / (2 * (π : ℂ))‖ *
        ‖(chiFactor z) ^ 2 * (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
          cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
          (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
        1 * (Cχ ^ 2 * (4 * T₁) *
          (rexp (1 / 16) * rexp (-(T₁ ^ 2 / 8)) *
            rexp (-(1 / 2) * y ^ 2)) * 4) := by
      refine mul_le_mul norm_one_div_two_pi_le ?_ (norm_nonneg _) zero_le_one
      rw [norm_div, norm_mul, norm_mul, div_eq_mul_inv]
      have h12 := mul_le_mul hchi_le hMw (norm_nonneg _) (by positivity)
      have h123 := mul_le_mul h12 hexp_y (norm_nonneg _) (by positivity)
      exact mul_le_mul h123 hinv (by positivity) (by positivity)
    calc ‖(1 : ℂ) / (2 * (π : ℂ))‖ *
          ‖(chiFactor z) ^ 2 * (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
            cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
            (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ *
          ‖headDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))‖
        ≤ (1 * (Cχ ^ 2 * (4 * T₁) *
            (rexp (1 / 16) * rexp (-(T₁ ^ 2 / 8)) * rexp (-(1 / 2) * y ^ 2)) *
            4)) * (48 * T₁ ^ 2) :=
          mul_le_mul hfac hhead (norm_nonneg _) (by positivity)
      _ = 4 * Cχ ^ 2 * rexp (1 / 16) * 192 *
            (T₁ ^ 3 * rexp (-(T₁ ^ 2 / 8))) * rexp (-(1 / 2) * y ^ 2) := by ring
      _ ≤ 4 * Cχ ^ 2 * rexp (1 / 16) * 192 * 128 * rexp (-(1 / 2) * y ^ 2) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hT3exp (by positivity)) (by positivity)
  · rw [zero_mul, norm_zero]; positivity

private lemma dyadic_J3b_L2_le {Cχ T₁ a b : ℝ} {M : ℕ} (hCχ : 0 < Cχ)
    (hχ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    (hT₁ : 2 ≤ T₁) (hab : a ≤ b) (hlen : b - a ≤ 4 * T₁)
    (hM1 : 1 ≤ M) (hM_le_T₁ : (M : ℝ) ≤ 4 * T₁)
    (hlogM_le : 1 + Real.log M ≤ 6 * Real.log T₁)
    (h1_le_log4 : 1 ≤ 16 * (Real.log T₁) ^ 4) :
    IntegrableOn (fun t : ℝ ↦ ‖dyadicJ3b M T₁ t‖ ^ 2) (Set.Ioc a b) ∧
    ∫ t in Set.Ioc a b, ‖dyadicJ3b M T₁ t‖ ^ 2 ≤
      (64 * (4 * Cχ ^ 2 * rexp (1 / 16) * 192 * 128 * √(2 * π)) ^ 2) *
        T₁ * (Real.log T₁) ^ 4 := by
  set K₃b : ℝ → ℝ → ℂ := fun t y ↦
    if T₁ / 2 < |y| then
      (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
        ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    else 0
  set G₃ : ℝ → ℝ → ℂ := fun t y ↦
    headDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
  have hK3_base := continuous_K3_base hM1
  have hG3_cont : Continuous (Function.uncurry G₃) :=
    (differentiable_headDiv M).continuous.comp (by fun_prop)
  set C3b_pt : ℝ := 4 * Cχ ^ 2 * rexp (1 / 16) * 192 * 128 * √(2 * π)
  have hpt3b : ∀ t ∈ Set.Ioc a b, ‖dyadicJ3b M T₁ t‖ ≤ C3b_pt := fun t _ ↦ by
    have hg_int : Integrable (fun y : ℝ ↦ rexp (-(1 / 2) * y ^ 2)) :=
      integrable_exp_neg_mul_sq (by norm_num)
    have hg_val : ∫ y : ℝ, rexp (-(1 / 2) * y ^ 2) = √(2 * π) := by
      rw [integral_gaussian (1 / 2 : ℝ)]; congr 1; ring
    have hterm : ∀ y : ℝ, ‖K₃b t y * G₃ t y‖ ≤
        (4 * Cχ ^ 2 * rexp (1 / 16) * 192 * 128) * rexp (-(1 / 2) * y ^ 2) := fun y ↦
      dyadic_J3b_term_le hCχ hχ_bd hT₁ hM1 hM_le_T₁ hlogM_le
    have hK3b_meas_t : AEStronglyMeasurable (fun y : ℝ ↦ K₃b t y * G₃ t y) volume := by
      have hm : MeasurableSet {y : ℝ | T₁ / 2 < |y|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      have hK : AEStronglyMeasurable (K₃b t) volume :=
        ((hK3_base.comp (continuous_const.prodMk continuous_id)
          ).aestronglyMeasurable.indicator hm).congr (Eventually.of_forall fun _ ↦ rfl)
      exact hK.mul (hG3_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
    have hint_t : Integrable (fun y : ℝ ↦ K₃b t y * G₃ t y) :=
      (hg_int.const_mul _).mono' hK3b_meas_t (Eventually.of_forall hterm)
    calc ‖dyadicJ3b M T₁ t‖ ≤ ∫ y : ℝ, ‖K₃b t y * G₃ t y‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, (4 * Cχ ^ 2 * rexp (1 / 16) * 192 * 128) *
            rexp (-(1 / 2) * y ^ 2) :=
          integral_mono hint_t.norm (hg_int.const_mul _) hterm
      _ = C3b_pt := by rw [integral_const_mul, hg_val]
  have hm_prod : MeasurableSet {p : ℝ × ℝ | T₁ / 2 < |p.2|} :=
    measurableSet_lt measurable_const (continuous_abs.comp continuous_snd).measurable
  have hK3b_meas : AEStronglyMeasurable (Function.uncurry K₃b)
      ((volume.restrict (Set.Ioc a b)).prod volume) :=
    (hK3_base.aestronglyMeasurable.indicator hm_prod).congr (Eventually.of_forall fun _ ↦ rfl)
  have hI6b : IntegrableOn (fun t : ℝ ↦ ‖dyadicJ3b M T₁ t‖ ^ 2) (Set.Ioc a b) := by
    refine (integrableOn_const (C := C3b_pt ^ 2) (by simp)).mono' ?_ ?_
    · exact ((hK3b_meas.mul hG3_cont.aestronglyMeasurable).integral_prod_right').norm.pow 2
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hpt3b t ht) 2
  refine ⟨hI6b, ?_⟩
  have hle_c : ∫ t in Set.Ioc a b, ‖dyadicJ3b M T₁ t‖ ^ 2 ≤ ∫ _t in Set.Ioc a b, C3b_pt ^ 2 :=
    integral_mono_ae hI6b (integrableOn_const (by simp))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
        pow_le_pow_left₀ (norm_nonneg _) (hpt3b t ht) 2)
  have hconst : ∫ _t in Set.Ioc a b, C3b_pt ^ 2 = (b - a) * C3b_pt ^ 2 := by
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul]
  rw [hconst] at hle_c
  refine hle_c.trans ?_
  calc (b - a) * C3b_pt ^ 2 ≤ (4 * T₁) * C3b_pt ^ 2 :=
        mul_le_mul_of_nonneg_right hlen (sq_nonneg _)
    _ = 4 * C3b_pt ^ 2 * T₁ * 1 := by ring
    _ ≤ 4 * C3b_pt ^ 2 * T₁ * (16 * (Real.log T₁) ^ 4) :=
        mul_le_mul_of_nonneg_left h1_le_log4 (by positivity)
    _ = _ := by dsimp only [C3b_pt]; ring

private lemma dyadic_J4_L2_le {C_tail Cχ T₁ a b : ℝ} {M : ℕ}
    (hC_tail : 0 < C_tail) (hCχ : 0 < Cχ)
    (htail_L2 : ∀ (M : ℕ) (ε v T : ℝ), 1 ≤ M → |ε| = 1 → 1 ≤ T → T ≤ (M : ℝ) →
      ∫ t in (-T)..T, ‖tailDiv M ((3 / 2 : ℂ) + ((ε * (t + v) : ℝ) : ℂ) * I)‖ ^ 2 ≤
        C_tail * (1 + Real.log M) ^ 3 / (M : ℝ))
    (hχ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    (hT₁ : 2 ≤ T₁) (hM1 : 1 ≤ M) (hT₁_le_M : 2 * T₁ ≤ (M : ℝ))
    (hshell : ∀ t ∈ Set.Ioc a b, T₁ ≤ |t| ∧ |t| ≤ 2 * T₁)
    (hlog3 : (1 + Real.log M) ^ 3 ≤ 432 * (Real.log T₁) ^ 4) :
    IntegrableOn (fun t : ℝ ↦ ‖dyadicJ4 M t‖ ^ 2) (Set.Ioc a b) ∧
    ∫ t in Set.Ioc a b, ‖dyadicJ4 M t‖ ^ 2 ≤
      (√π * (25 * Cχ ^ 4 * rexp 1 ^ 2) *
        (∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * rexp (-(y ^ 2))) * (432 * C_tail)) *
        T₁ * (Real.log T₁) ^ 4 := by
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hM_ne : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM1)]
  have hsub : Set.Ioc a b ⊆ Set.Icc (-(2 * T₁)) (2 * T₁) := fun t ht ↦ abs_le.mp (hshell t ht).2
  set K₄ : ℝ → ℝ → ℂ := fun t y ↦
    (1 / (2 * (π : ℂ))) * ((chiFactor ((1 / 2 : ℂ) + (t : ℂ) * I +
      (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
      (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) *
      cexp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) / ((-1 : ℂ) + (y : ℂ) * I))
  set G₄ : ℝ → ℝ → ℂ := fun t y ↦
    tailDiv M (1 - ((1 / 2 : ℂ) + (t : ℂ) * I) - ((-1 : ℂ) + (y : ℂ) * I))
  set C_t32 : ℝ := ∑' n : ℕ, (divCount n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)
  have hK4_cont : Continuous (Function.uncurry K₄) :=
    continuous_iff_continuousAt.mpr fun p ↦ by
      have hopen : IsOpen {z : ℂ | z.re < 1} := isOpen_lt Complex.continuous_re continuous_const
      have hmem : (1 / 2 : ℂ) + (p.1 : ℂ) * I + (-1 : ℂ) + (p.2 : ℂ) * I ∈
          {z : ℂ | z.re < 1} := by simp; norm_num
      have hne : (-1 : ℂ) + (p.2 : ℂ) * I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this
      have h1 := (ContinuousAt.comp (g := chiFactor)
        (f := fun q : ℝ × ℝ ↦ (1 / 2 : ℂ) + (q.1 : ℂ) * I + (-1 : ℂ) + (q.2 : ℂ) * I)
        ((differentiableOn_chiFactor _ hmem).differentiableAt (hopen.mem_nhds hmem)).continuousAt
        (by fun_prop)).pow 2
      have h2 : ContinuousAt (fun q : ℝ × ℝ ↦ (M : ℂ) ^ ((-1 : ℂ) + (q.2 : ℂ) * I)) p :=
        (Continuous.const_cpow (by fun_prop) (Or.inl hM_ne)).continuousAt
      have h3 : ContinuousAt
          (fun q : ℝ × ℝ ↦ cexp (((-1 : ℂ) + (q.2 : ℂ) * I) ^ 2)) p := by fun_prop
      exact continuousAt_const.mul (((h1.mul h2).mul h3).div (by fun_prop) hne)
  have hG4_cont : Continuous (Function.uncurry G₄) := by
    have heq : Function.uncurry G₄ = fun p : ℝ × ℝ ↦
        (riemannZeta (1 - ((1 / 2 : ℂ) + (p.1 : ℂ) * I) - ((-1 : ℂ) + (p.2 : ℂ) * I))) ^ 2 -
          headDiv M (1 - ((1 / 2 : ℂ) + (p.1 : ℂ) * I) - ((-1 : ℂ) + (p.2 : ℂ) * I)) :=
      funext fun p ↦ by
        dsimp only [Function.uncurry, G₄]
        have hre : 1 < (1 - ((1 / 2 : ℂ) + (p.1 : ℂ) * I) - ((-1 : ℂ) + (p.2 : ℂ) * I)).re := by
          simp; norm_num
        linear_combination -(riemannZeta_sq_eq_headDiv_add_tailDiv M hre)
    rw [heq]
    have hζ : Continuous (fun p : ℝ × ℝ ↦
        riemannZeta (1 - ((1 / 2 : ℂ) + (p.1 : ℂ) * I) - ((-1 : ℂ) + (p.2 : ℂ) * I))) :=
      continuous_iff_continuousAt.mpr fun p ↦ by
        have hne : 1 - ((1 / 2 : ℂ) + (p.1 : ℂ) * I) - ((-1 : ℂ) + (p.2 : ℂ) * I) ≠ 1 :=
          fun h0 ↦ by
            have := congrArg Complex.re h0
            simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.div_ofNat_re,
              Complex.mul_re, Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im,
              Complex.I_im, mul_one, sub_zero, add_zero, Complex.neg_re] at this
            norm_num at this
        exact ContinuousAt.comp (g := riemannZeta)
          (f := fun q : ℝ × ℝ ↦ 1 - ((1 / 2 : ℂ) + (q.1 : ℂ) * I) - ((-1 : ℂ) + (q.2 : ℂ) * I))
          (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)
    exact (hζ.pow 2).sub ((differentiable_headDiv M).continuous.comp (by fun_prop))
  have hpair := integral_norm_integral_sq_le (a := a) (b := b)
    (A := 5 * Cχ ^ 2 * rexp 1 * T₁) (B := C_tail * (1 + Real.log M) ^ 3 / (M : ℝ)) (m := 2)
    (C_G := C_t32) (K := K₄) (G := G₄) (by positivity)
    hK4_cont.aestronglyMeasurable hG4_cont.aestronglyMeasurable
    (fun _ _ ↦ (hK4_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun _ _ ↦ (hG4_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun t ht y ↦ by
      dsimp only [K₄]
      set z : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I + (-1 : ℂ) + (y : ℂ) * I
      have hchi_le : ‖(chiFactor z) ^ 2‖ ≤ 9 * Cχ ^ 2 * T₁ ^ 2 * (1 + |y|) ^ (2 : ℝ) := by
        rw [norm_pow]
        have h := hχ_bd z (by simp [z]; norm_num) (by simp [z]; norm_num)
        rw [show (1 / 2 : ℝ) - z.re = 1 by simp [z], Real.rpow_one] at h
        have h1z : 1 + |z.im| ≤ (3 * T₁) * (1 + |y|) := by
          rw [show z.im = t + y by simp [z]]
          have h1 := abs_add_le t y
          have h2 := (hshell t ht).2
          nlinarith [abs_nonneg y]
        have hsq := pow_le_pow_left₀ (norm_nonneg _)
          (h.trans (mul_le_mul_of_nonneg_left h1z hCχ.le)) 2
        rw [mul_pow, mul_pow, mul_pow, ← Real.rpow_two (1 + |y|)] at hsq
        nlinarith
      have hMw : ‖(M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I)‖ ≤ (2 * T₁)⁻¹ := by
        rw [norm_nat_cpow_eq hM1, show ((-1 : ℂ) + (y : ℂ) * I).re = -1 by simp,
          Real.rpow_neg_one]
        exact inv_anti₀ (by linarith) hT₁_le_M
      have hexp : ‖cexp (((-1 : ℂ) + (y : ℂ) * I) ^ 2)‖ =
          rexp 1 * rexp (-(y ^ 2)) := by
        have hre : (((-1 : ℂ) + (y : ℂ) * I) ^ 2).re = 1 + -(y ^ 2) := by
          simp [sq, Complex.mul_re]; ring
        rw [Complex.norm_exp, hre, Real.exp_add]
      have hden : 1 ≤ ‖(-1 : ℂ) + (y : ℂ) * I‖ := by
        simpa using Complex.abs_re_le_norm ((-1 : ℂ) + (y : ℂ) * I)
      have hprod : (9 * Cχ ^ 2 * T₁ ^ 2 * (1 + |y|) ^ (2 : ℝ)) * (2 * T₁)⁻¹ ≤
          5 * Cχ ^ 2 * T₁ * (1 + |y|) ^ (2 : ℝ) := by
        have heq : (9 * Cχ ^ 2 * T₁ ^ 2 * (1 + |y|) ^ (2 : ℝ)) * (2 * T₁)⁻¹ =
            (9 / 2) * Cχ ^ 2 * T₁ * (1 + |y|) ^ (2 : ℝ) := by
          field_simp [(by linarith : T₁ ≠ 0)]
        rw [heq]; have hnn : 0 ≤ Cχ ^ 2 * T₁ * (1 + |y|) ^ (2 : ℝ) := by positivity
        linarith
      rw [norm_mul]
      refine (mul_le_mul norm_one_div_two_pi_le ?_ (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      rw [norm_div, norm_mul, norm_mul, hexp]
      calc ‖(chiFactor z) ^ 2‖ * ‖(M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I)‖ *
            (rexp 1 * rexp (-(y ^ 2))) / ‖(-1 : ℂ) + (y : ℂ) * I‖
          ≤ ‖(chiFactor z) ^ 2‖ * ‖(M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I)‖ *
              (rexp 1 * rexp (-(y ^ 2))) := div_le_self (by positivity) hden
        _ ≤ (9 * Cχ ^ 2 * T₁ ^ 2 * (1 + |y|) ^ (2 : ℝ)) * (2 * T₁)⁻¹ *
              (rexp 1 * rexp (-(y ^ 2))) := by gcongr
        _ ≤ (5 * Cχ ^ 2 * T₁ * (1 + |y|) ^ (2 : ℝ)) *
              (rexp 1 * rexp (-(y ^ 2))) :=
            mul_le_mul_of_nonneg_right hprod (by positivity)
        _ = 5 * Cχ ^ 2 * rexp 1 * T₁ * (1 + |y|) ^ (2 : ℝ) * rexp (-(y ^ 2)) := by ring)
    (fun _ _ _ ↦ by dsimp only [G₄]; exact norm_tailDiv_le M (by norm_num) (by simp; norm_num))
    (fun y ↦ by
      have h1 := setIntegral_Ioc_le_interval_symm (f := fun t : ℝ ↦ ‖G₄ t y‖ ^ 2) (by linarith)
        hsub ((hG4_cont.comp (continuous_id.prodMk continuous_const)).norm.pow 2)
        (fun _ ↦ sq_nonneg _)
      have h2 := htail_L2 M (-1) y (2 * T₁) hM1 (by norm_num) (by linarith) hT₁_le_M
      have heq : ∀ t : ℝ, G₄ t y =
          tailDiv M ((3 / 2 : ℂ) + (((-1 : ℝ) * (t + y) : ℝ) : ℂ) * I) := fun t ↦ by
        dsimp only [G₄]; congr 1; push_cast; ring
      simp_rw [← heq] at h2
      exact h1.trans h2)
  refine ⟨hpair.1, hpair.2.trans ?_⟩
  have hI4_nn : 0 ≤ ∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * rexp (-(y ^ 2)) :=
    integral_nonneg fun _ ↦ by positivity
  rw [show (2 : ℝ) * 2 = 4 by norm_num]
  have hT_div : T₁ ^ 2 / (M : ℝ) ≤ T₁ := by rw [div_le_iff₀ hM_pos]; nlinarith
  calc √π * (5 * Cχ ^ 2 * rexp 1 * T₁) ^ 2 *
        (∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * rexp (-(y ^ 2))) *
        (C_tail * (1 + Real.log M) ^ 3 / (M : ℝ))
      = √π * (25 * Cχ ^ 4 * rexp 1 ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * rexp (-(y ^ 2))) * C_tail *
          (T₁ ^ 2 / (M : ℝ)) * (1 + Real.log M) ^ 3 := by ring
    _ ≤ √π * (25 * Cχ ^ 4 * rexp 1 ^ 2) *
          (∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * rexp (-(y ^ 2))) * C_tail *
          T₁ * (432 * (Real.log T₁) ^ 4) := by gcongr
    _ = _ := by ring

private lemma dyadic_pointwise_bound {C_res Cχ T₁ t : ℝ} {M : ℕ}
    (hC_res : 0 < C_res) (hCχ : 0 < Cχ)
    (hχ_bd : ∀ z : ℂ, -(1 / 2 : ℝ) ≤ z.re → z.re ≤ 3 / 4 →
      ‖chiFactor z‖ ≤ Cχ * (1 + |z.im|) ^ (1 / 2 - z.re))
    (hT₁ : 2 ≤ T₁) (hM1 : 1 ≤ M) (ht_lo : T₁ ≤ |t|) (ht_hi : |t| ≤ 2 * T₁)
    (hdecomp : ∀ (M : ℕ), 1 ≤ M → ∀ t : ℝ, 2 ≤ |t| →
      let s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
      ∃ R : ℂ, ‖R‖ ≤ C_res * √M * (1 + Real.log M + |t|) * rexp (-(t ^ 2)) ∧
        (riemannZeta s) ^ 2 =
          headDiv M s + (chiFactor s) ^ 2 * headDiv M (1 - s) - R +
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, headDiv M (s + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              (M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              cexp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
              ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) +
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, tailDiv M (s + (1 : ℂ) + (y : ℂ) * I) *
              (M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
              cexp (((1 : ℂ) + (y : ℂ) * I) ^ 2) /
              ((1 : ℂ) + (y : ℂ) * I)) -
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, (chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
              headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) *
              (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
              (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) -
          (1 / (2 * (π : ℂ))) *
            (∫ y : ℝ, (chiFactor (s + (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
              tailDiv M (1 - s - ((-1 : ℂ) + (y : ℂ) * I)) *
              (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) *
              cexp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) /
              ((-1 : ℂ) + (y : ℂ) * I))) :
    ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤
      7 * (‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 +
        (C_res * √M * (1 + Real.log M + 2 * T₁) * rexp (-(T₁ ^ 2))) ^ 2 +
        ‖dyadicJ1 M t‖ ^ 2 + ‖dyadicJ2 M t‖ ^ 2 +
        (2 * ‖dyadicJ3a M T₁ t‖ ^ 2 + 2 * ‖dyadicJ3b M T₁ t‖ ^ 2) +
        ‖dyadicJ4 M t‖ ^ 2) := by
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM1)]
  obtain ⟨R, hR_bd, hEq⟩ := hdecomp M hM1 t (hT₁.trans ht_lo)
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have h1ms : 1 - s = (1 / 2 : ℂ) - (t : ℂ) * I := by dsimp only [s]; ring
  have hchi_s : ‖(chiFactor s) ^ 2‖ ≤ Cχ ^ 2 := by
    rw [norm_pow]
    have h := hχ_bd s (by simp [s]) (by simp [s]; norm_num)
    rw [show (1 / 2 : ℝ) - s.re = 0 by simp [s], Real.rpow_zero, mul_one] at h
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hJ1_eq : dyadicJ1 M t = (1 / (2 * (π : ℂ))) *
      ∫ y : ℝ, headDiv M (s + (-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        (M : ℂ) ^ ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        cexp (((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        ((-(1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) := by
    dsimp only [dyadicJ1, s]; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hJ2_eq : dyadicJ2 M t = (1 / (2 * (π : ℂ))) *
      ∫ y : ℝ, tailDiv M (s + (1 : ℂ) + (y : ℂ) * I) *
        (M : ℂ) ^ ((1 : ℂ) + (y : ℂ) * I) *
        cexp (((1 : ℂ) + (y : ℂ) * I) ^ 2) / ((1 : ℂ) + (y : ℂ) * I) := by
    dsimp only [dyadicJ2, s]; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hJ4_eq : dyadicJ4 M t = (1 / (2 * (π : ℂ))) *
      ∫ y : ℝ, (chiFactor (s + (-1 : ℂ) + (y : ℂ) * I)) ^ 2 *
        tailDiv M (1 - s - ((-1 : ℂ) + (y : ℂ) * I)) *
        (M : ℂ) ^ ((-1 : ℂ) + (y : ℂ) * I) *
        cexp (((-1 : ℂ) + (y : ℂ) * I) ^ 2) / ((-1 : ℂ) + (y : ℂ) * I) := by
    dsimp only [dyadicJ4, s]; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ ↦ by ring)
  have hJ3_eq : (1 / (2 * (π : ℂ))) *
      ∫ y : ℝ, (chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) = dyadicJ3a M T₁ t + dyadicJ3b M T₁ t := by
    set B3 : ℝ → ℂ := fun y ↦
      ((1 / (2 * (π : ℂ))) * ((chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
        (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
        cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
        (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))) *
      headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
    have hB3_int : Integrable B3 := by
      have hc : Continuous B3 :=
        ((continuous_K3_base hM1).comp (continuous_const.prodMk continuous_id)).mul
          ((differentiable_headDiv M).continuous.comp (by fun_prop))
      refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul
        (4 * Cχ ^ 2 * (M : ℝ) * rexp (1 / 16) * ((M : ℝ) * (1 + Real.log M)))).mono'
        hc.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      set z : ℂ := s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I
      have hchi_le : ‖(chiFactor z) ^ 2‖ ≤ Cχ ^ 2 := by
        rw [norm_pow]
        have h := hχ_bd z (by simp [z, s]; norm_num) (by simp [z, s]; norm_num)
        rw [show (1 / 2 : ℝ) - z.re = -(1 / 4 : ℝ) by simp [z, s]] at h
        exact pow_le_pow_left₀ (norm_nonneg _) (h.trans (mul_le_of_le_one_right hCχ.le
          (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg z.im])
            (by norm_num)))) 2
      have hMw : ‖(M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ (M : ℝ) := by
        rw [norm_nat_cpow_eq hM1, show (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I).re = 1 / 4 by simp]
        exact (Real.rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hM1)
          (by norm_num : (1 / 4 : ℝ) ≤ 1)).trans_eq (Real.rpow_one _)
      have hexp : ‖cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2)‖ =
          rexp (1 / 16) * rexp (-1 * y ^ 2) := by
        have hre : ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2).re = 1 / 16 + -1 * y ^ 2 := by
          simp [sq, Complex.mul_re]; ring
        rw [Complex.norm_exp, hre, Real.exp_add]
      have hinv := inv_norm_quarter_add_I_le y
      have hhd : ‖headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
          (M : ℝ) * (1 + Real.log M) :=
        norm_headDiv_le_of_re_nonneg hM1 (by simp [s]; norm_num)
      dsimp only [B3]; rw [norm_mul, norm_mul]
      have hfac : ‖(1 : ℂ) / (2 * (π : ℂ))‖ *
          ‖(chiFactor z) ^ 2 * (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
            cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
            (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
          1 * (Cχ ^ 2 * (M : ℝ) * (rexp (1 / 16) * rexp (-1 * y ^ 2)) * 4) := by
        refine mul_le_mul norm_one_div_two_pi_le ?_ (norm_nonneg _) zero_le_one
        rw [norm_div, norm_mul, norm_mul, hexp, div_eq_mul_inv]
        gcongr
      calc ‖(1 : ℂ) / (2 * (π : ℂ))‖ *
            ‖(chiFactor z) ^ 2 * (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
              cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
              (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)‖ *
            ‖headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))‖
          ≤ (1 * (Cχ ^ 2 * (M : ℝ) * (rexp (1 / 16) * rexp (-1 * y ^ 2)) * 4)) *
              ((M : ℝ) * (1 + Real.log M)) :=
            mul_le_mul hfac hhd (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have hF3a : Integrable (fun y : ℝ ↦
        (if |y| ≤ T₁ / 2 then
          (1 / (2 * (π : ℂ))) * ((chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
            (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
            cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
            (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
        else 0) * headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))) := by
      have hm : MeasurableSet {y : ℝ | |y| ≤ T₁ / 2} :=
        measurableSet_le continuous_abs.measurable measurable_const
      exact (hB3_int.indicator hm).congr (Eventually.of_forall fun y ↦ by
        simp only [Set.indicator, Set.mem_ofPred_eq, B3]; split_ifs <;> simp)
    have hF3b : Integrable (fun y : ℝ ↦
        (if T₁ / 2 < |y| then
          (1 / (2 * (π : ℂ))) * ((chiFactor (s + ((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I)) ^ 2 *
            (M : ℂ) ^ (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) *
            cexp ((((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I) ^ 2) /
            (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))
        else 0) * headDiv M (1 - s - (((1 / 4 : ℝ) : ℂ) + (y : ℂ) * I))) := by
      have hm : MeasurableSet {y : ℝ | T₁ / 2 < |y|} :=
        measurableSet_lt measurable_const continuous_abs.measurable
      exact (hB3_int.indicator hm).congr (Eventually.of_forall fun y ↦ by
        simp only [Set.indicator, Set.mem_ofPred_eq, B3]; split_ifs <;> simp)
    dsimp only [dyadicJ3a, dyadicJ3b]; rw [← integral_add hF3a hF3b, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : |y| ≤ T₁ / 2
    · have hy' : ¬(T₁ / 2 < |y|) := not_lt.mpr hy
      simp only [hy, hy', ↓reduceIte, zero_mul, add_zero, s]; ring
    · have hy' : T₁ / 2 < |y| := not_le.mp hy
      simp only [hy, hy', ↓reduceIte, zero_mul, zero_add, s]; ring
  have h7 := norm_sum_seven_sq_le (headDiv M s) ((chiFactor s) ^ 2 * headDiv M (1 - s))
    (-R) (dyadicJ1 M t) (dyadicJ2 M t) (-(dyadicJ3a M T₁ t + dyadicJ3b M T₁ t)) (-dyadicJ4 M t)
  have heq_sum : (riemannZeta s) ^ 2 =
      headDiv M s + (chiFactor s) ^ 2 * headDiv M (1 - s) + (-R) +
      dyadicJ1 M t + dyadicJ2 M t + (-(dyadicJ3a M T₁ t + dyadicJ3b M T₁ t)) + (-dyadicJ4 M t) := by
    rw [hEq, ← hJ1_eq, ← hJ2_eq, hJ3_eq, ← hJ4_eq]; ring
  rw [show ‖riemannZeta s‖ ^ 4 = ‖(riemannZeta s) ^ 2‖ ^ 2 by rw [norm_pow]; ring, heq_sum]
  refine h7.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  rw [norm_neg, norm_neg, norm_neg, h1ms, norm_mul, mul_pow]
  have hchi4 : ‖(chiFactor s) ^ 2‖ ^ 2 ≤ Cχ ^ 4 := by
    have := pow_le_pow_left₀ (norm_nonneg _) hchi_s 2; nlinarith
  have hR2 : ‖R‖ ^ 2 ≤
      (C_res * √M * (1 + Real.log M + 2 * T₁) * rexp (-(T₁ ^ 2))) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) (hR_bd.trans ?_) 2
    have hexp_le : rexp (-(t ^ 2)) ≤ rexp (-(T₁ ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : T₁ ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ (by linarith) ht_lo 2
      rw [sq_abs] at h1; linarith
    exact mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      hexp_le (Real.exp_pos _).le (by positivity)
  have hJ3_sq : ‖dyadicJ3a M T₁ t + dyadicJ3b M T₁ t‖ ^ 2 ≤
      2 * ‖dyadicJ3a M T₁ t‖ ^ 2 + 2 * ‖dyadicJ3b M T₁ t‖ ^ 2 := by
    have := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (dyadicJ3a M T₁ t) (dyadicJ3b M T₁ t)) 2
    nlinarith [sq_nonneg (‖dyadicJ3a M T₁ t‖ - ‖dyadicJ3b M T₁ t‖)]
  have hterm2 : ‖chiFactor s ^ 2‖ ^ 2 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 ≤
      Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hchi4 (sq_nonneg _)
  linarith

private lemma exists_dyadic_fourth_moment_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T₁ a b : ℝ), 2 ≤ T₁ → a ≤ b →
      (∀ t ∈ Set.Ioc a b, T₁ ≤ |t| ∧ |t| ≤ 2 * T₁) →
      ∫ t in a..b, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤
        C * T₁ * (Real.log T₁) ^ 4 := by
  obtain ⟨C_res, hC_res, hdecomp⟩ := exists_zeta_sq_decomposition
  obtain ⟨C_tail, hC_tail, htail_L2⟩ := exists_integral_norm_tailDiv_shift_sq_le
  obtain ⟨Cχ, hCχ, hχ_bd⟩ := exists_norm_chiFactor_le
  set I₀ : ℝ := ∫ y : ℝ, (1 + |y|) ^ (0 : ℝ) * rexp (-(y ^ 2))
  set I₄ : ℝ := ∫ y : ℝ, (1 + |y|) ^ (4 : ℝ) * rexp (-(y ^ 2))
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun _ ↦ by positivity
  have hI₄_nn : 0 ≤ I₄ := integral_nonneg fun _ ↦ by positivity
  set C₁ : ℝ := 77760
  set C₂ : ℝ := Cχ ^ 4 * 77760
  set C₃ : ℝ := 16384 * C_res ^ 2
  set C₄ : ℝ := √π * (16 * rexp (1 / 16) ^ 2) * I₀ * (120 * 432)
  set C₅ : ℝ := √π * (rexp 1) ^ 2 * I₀ * (4 * 432 * C_tail)
  set C₆a : ℝ := √π * (256 * Cχ ^ 4 * rexp (1 / 16) ^ 2) * I₀ * (120 * 432)
  set C₆b : ℝ := 64 * (4 * Cχ ^ 2 * rexp (1 / 16) * 192 * 128 * √(2 * π)) ^ 2
  set C₇ : ℝ := √π * (25 * Cχ ^ 4 * rexp 1 ^ 2) * I₄ * (432 * C_tail)
  set C_all : ℝ := 7 * (C₁ + C₂ + C₃ + C₄ + C₅ + 2 * C₆a + 2 * C₆b + C₇)
  refine ⟨C_all, by positivity, fun T₁ a b hT₁ hab hshell ↦ ?_⟩
  set M : ℕ := ⌈2 * T₁⌉₊
  have hT₁_le_M : 2 * T₁ ≤ (M : ℝ) := Nat.le_ceil _
  have hM_le_T₁ : (M : ℝ) ≤ 4 * T₁ := by
    have h1 := (Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ 2 * T₁)).le; linarith
  have hM1 : 1 ≤ M := by
    have : (1 : ℝ) ≤ M := by linarith
    exact_mod_cast this
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hlogT₁_ge : 1 / 2 ≤ Real.log T₁ := by
    have h1 : Real.log 2 ≤ Real.log T₁ := Real.log_le_log (by norm_num) hT₁
    linarith [Real.log_two_gt_d9]
  have h1_le_log4 : 1 ≤ 16 * (Real.log T₁) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num) hlogT₁_ge 4; norm_num at h; linarith
  have hlogM_le : 1 + Real.log M ≤ 6 * Real.log T₁ := by
    have h1 : Real.log M ≤ Real.log (4 * T₁) := Real.log_le_log hM_pos hM_le_T₁
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have h4 : Real.log 4 ≤ 2 * Real.log T₁ := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [this]; linarith [Real.log_le_log (by norm_num) hT₁]
    linarith
  have hlogM_nn : 0 ≤ 1 + Real.log M := by
    linarith [Real.log_nonneg (Nat.one_le_cast (α := ℝ).mpr hM1)]
  have hlogM_le_pow4 : (1 + Real.log M) ^ 4 ≤ 1296 * (Real.log T₁) ^ 4 := by
    have h := pow_le_pow_left₀ hlogM_nn hlogM_le 4; nlinarith
  have hlogM_le_pow3 : (1 + Real.log M) ^ 3 ≤ 432 * (Real.log T₁) ^ 4 := by
    have h1 : (1 + Real.log M) ^ 3 ≤ (6 * Real.log T₁) ^ 3 :=
      pow_le_pow_left₀ hlogM_nn hlogM_le 3
    have h2 : (6 * Real.log T₁) ^ 3 = 216 * (Real.log T₁) ^ 3 := by ring
    nlinarith [sq_nonneg (Real.log T₁)]
  set T₂ : ℝ := 2 * T₁
  have hsub_T₂ : Set.Ioc a b ⊆ Set.Icc (-T₂) T₂ := fun t ht ↦ abs_le.mp (hshell t ht).2
  have hlen_ab : b - a ≤ 4 * T₁ := by
    by_cases hlt : a < b
    · have hb_mem : b ∈ Set.Ioc a b := ⟨hlt, le_rfl⟩
      have ha_le : -T₂ ≤ a := by
        by_contra h; push Not at h
        have hmem : (a + min b (-T₂)) / 2 ∈ Set.Ioc a b := by
          constructor
          · have : a < min b (-T₂) := lt_min hlt h; linarith
          · linarith [min_le_left b (-T₂)]
        have hbad := (abs_le.mp (hshell _ hmem).2).1
        have : (a + min b (-T₂)) / 2 < -T₂ := by linarith [min_le_right b (-T₂)]
        linarith
      have hb_le : b ≤ T₂ := (abs_le.mp (hshell b hb_mem).2).2
      dsimp only [T₂] at ha_le hb_le; linarith
    · linarith
  have hI1 : IntegrableOn (fun t : ℝ ↦ ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2)
      (Set.Ioc a b) :=
    ((((differentiable_headDiv M).continuous.comp (by fun_prop)).norm.pow 2).continuousOn
      ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hB1 : ∫ t in Set.Ioc a b, ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 ≤
      C₁ * T₁ * (Real.log T₁) ^ 4 := by
    have hc1 : Continuous (fun t : ℝ ↦ ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) :=
      ((differentiable_headDiv M).continuous.comp (by fun_prop)).norm.pow 2
    have h1 := setIntegral_Ioc_le_interval_symm (by dsimp only [T₂]; linarith) hsub_T₂ hc1
      (fun _ ↦ sq_nonneg _)
    have h2 := integral_norm_headDiv_shift_sq_le M (1 / 2) 1 0 T₂ (by norm_num)
      (by dsimp only [T₂]; linarith)
    simp only [one_mul, add_zero, show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by push_cast; rfl,
      show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    have hTM : T₂ + (M : ℝ) ≤ 6 * T₁ := by dsimp only [T₂]; linarith
    refine h1.trans (h2.trans ?_)
    calc 10 * (T₂ + (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / (n : ℝ)
        ≤ 10 * (6 * T₁) * (1 + Real.log M) ^ 4 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hTM (by norm_num)) (sum_divCount_sq_div_le M hM1)
            (sum_nonneg fun _ _ ↦ by positivity) (by positivity)
      _ ≤ 60 * T₁ * (1296 * (Real.log T₁) ^ 4) := by
          have : 10 * (6 * T₁) = 60 * T₁ := by ring
          rw [this]; exact mul_le_mul_of_nonneg_left hlogM_le_pow4 (by positivity)
      _ = C₁ * T₁ * (Real.log T₁) ^ 4 := by dsimp only [C₁]; ring
  have hI2 : IntegrableOn (fun t : ℝ ↦ Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2)
      (Set.Ioc a b) :=
    ((continuous_const.mul
      (((differentiable_headDiv M).continuous.comp (by fun_prop)).norm.pow 2)).continuousOn
      ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hB2 : ∫ t in Set.Ioc a b, Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 ≤
      C₂ * T₁ * (Real.log T₁) ^ 4 := by
    rw [integral_const_mul]
    have hc2 : Continuous (fun t : ℝ ↦ ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2) :=
      ((differentiable_headDiv M).continuous.comp (by fun_prop)).norm.pow 2
    have h1 := setIntegral_Ioc_le_interval_symm (by dsimp only [T₂]; linarith) hsub_T₂ hc2
      (fun _ ↦ sq_nonneg _)
    have h2 := integral_norm_headDiv_shift_sq_le M (1 / 2) (-1) 0 T₂ (by norm_num)
      (by dsimp only [T₂]; linarith)
    have heq2 : ∀ t : ℝ, ((1 / 2 : ℝ) : ℂ) + (((-1 : ℝ) * (t + 0) : ℝ) : ℂ) * I =
        (1 / 2 : ℂ) - (t : ℂ) * I := fun t ↦ by push_cast; ring
    simp_rw [heq2, show 2 * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    have hTM : T₂ + (M : ℝ) ≤ 6 * T₁ := by dsimp only [T₂]; linarith
    have h2' : ∫ t in Set.Ioc a b, ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 ≤
        77760 * T₁ * (Real.log T₁) ^ 4 := by
      refine h1.trans (h2.trans ?_)
      calc 10 * (T₂ + (M : ℝ)) * ∑ n ∈ Finset.Icc 1 M, (divCount n : ℝ) ^ 2 / (n : ℝ)
          ≤ 10 * (6 * T₁) * (1 + Real.log M) ^ 4 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hTM (by norm_num))
              (sum_divCount_sq_div_le M hM1) (sum_nonneg fun _ _ ↦ by positivity)
              (by positivity)
        _ ≤ 60 * T₁ * (1296 * (Real.log T₁) ^ 4) := by
            have : 10 * (6 * T₁) = 60 * T₁ := by ring
            rw [this]; exact mul_le_mul_of_nonneg_left hlogM_le_pow4 (by positivity)
        _ = 77760 * T₁ * (Real.log T₁) ^ 4 := by ring
    calc Cχ ^ 4 * ∫ t in Set.Ioc a b, ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2
        ≤ Cχ ^ 4 * (77760 * T₁ * (Real.log T₁) ^ 4) :=
          mul_le_mul_of_nonneg_left h2' (by positivity)
      _ = C₂ * T₁ * (Real.log T₁) ^ 4 := by dsimp only [C₂]; ring
  set R_val : ℝ := C_res * √M * (1 + Real.log M + 2 * T₁) * rexp (-(T₁ ^ 2))
  have hI3 : IntegrableOn (fun _ : ℝ ↦ R_val ^ 2) (Set.Ioc a b) := integrableOn_const (by simp)
  have hB3 : ∫ _t in Set.Ioc a b, R_val ^ 2 ≤ C₃ * T₁ * (Real.log T₁) ^ 4 := by
    have hR_le : R_val ≤ 16 * C_res := by
      have hsqM : √M ≤ 2 * T₁ := by rw [Real.sqrt_le_left (by linarith)]; nlinarith
      have hlogT : Real.log T₁ ≤ T₁ := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < T₁); linarith
      have hsum : 1 + Real.log M + 2 * T₁ ≤ 8 * T₁ := by linarith
      have hexp : T₁ ^ 2 * rexp (-(T₁ ^ 2)) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith [Real.add_one_le_exp (T₁ ^ 2)]
      dsimp only [R_val]
      calc C_res * √M * (1 + Real.log M + 2 * T₁) * rexp (-(T₁ ^ 2))
          ≤ C_res * (2 * T₁) * (8 * T₁) * rexp (-(T₁ ^ 2)) := by
            have h1 : √M * (1 + Real.log M + 2 * T₁) ≤ (2 * T₁) * (8 * T₁) :=
              mul_le_mul hsqM hsum (by linarith) (by positivity)
            calc C_res * √M * (1 + Real.log M + 2 * T₁) * rexp (-(T₁ ^ 2))
                = C_res * (√M * (1 + Real.log M + 2 * T₁)) * rexp (-(T₁ ^ 2)) := by
                  ring
              _ ≤ C_res * ((2 * T₁) * (8 * T₁)) * rexp (-(T₁ ^ 2)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hC_res.le)
                    (Real.exp_pos _).le
              _ = _ := by ring
        _ = 16 * C_res * (T₁ ^ 2 * rexp (-(T₁ ^ 2))) := by ring
        _ ≤ 16 * C_res * 1 := mul_le_mul_of_nonneg_left hexp (by positivity)
        _ = 16 * C_res := mul_one _
    have hR2_le : R_val ^ 2 ≤ (16 * C_res) ^ 2 :=
      pow_le_pow_left₀ (by dsimp only [R_val]; positivity) hR_le 2
    rw [← intervalIntegral.integral_of_le hab, intervalIntegral.integral_const, smul_eq_mul]
    calc (b - a) * R_val ^ 2 ≤ (4 * T₁) * (16 * C_res) ^ 2 :=
          mul_le_mul hlen_ab hR2_le (sq_nonneg _) (by positivity)
      _ = 1024 * C_res ^ 2 * T₁ * 1 := by ring
      _ ≤ 1024 * C_res ^ 2 * T₁ * (16 * (Real.log T₁) ^ 4) :=
          mul_le_mul_of_nonneg_left h1_le_log4 (by positivity)
      _ = C₃ * T₁ * (Real.log T₁) ^ 4 := by dsimp only [C₃]; ring
  have hB4 := dyadic_J1_L2_le hT₁ hM1 hM_le_T₁ hsub_T₂ hlogM_le_pow3
  have hB5 := dyadic_J2_L2_le hC_tail htail_L2 hT₁ hM1 hT₁_le_M hM_le_T₁ hsub_T₂ hlogM_le_pow3
  have hB6a := dyadic_J3a_L2_le hCχ hχ_bd hT₁ hM1 hM_le_T₁ hshell hlogM_le_pow3
  have hB6b := dyadic_J3b_L2_le hCχ hχ_bd hT₁ hab hlen_ab hM1 hM_le_T₁ hlogM_le h1_le_log4
  have hB7 := dyadic_J4_L2_le hC_tail hCχ htail_L2 hχ_bd hT₁ hM1 hT₁_le_M hshell hlogM_le_pow3
  have hζ_intOn : IntegrableOn (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4)
      (Set.Ioc a b) := by
    have hcont : Continuous (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4) :=
      ((continuous_iff_continuousAt.mpr fun t ↦ by
        have hne : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 1 := fun h0 ↦ by
          have := congrArg Complex.re h0; simp at this
        exact ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * I)
          (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)).norm).pow 4
    exact hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hI6 : IntegrableOn (fun t : ℝ ↦ 2 * ‖dyadicJ3a M T₁ t‖ ^ 2 + 2 * ‖dyadicJ3b M T₁ t‖ ^ 2)
      (Set.Ioc a b) :=
    (hB6a.1.const_mul 2).add (hB6b.1.const_mul 2)
  have hS12 : IntegrableOn (fun t : ℝ ↦
      ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2) (Set.Ioc a b) := hI1.add hI2
  have hS13 : IntegrableOn (fun t : ℝ ↦
      ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 + R_val ^ 2) (Set.Ioc a b) :=
    hS12.add hI3
  have hS14 : IntegrableOn (fun t : ℝ ↦
      ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 + R_val ^ 2 +
        ‖dyadicJ1 M t‖ ^ 2) (Set.Ioc a b) := hS13.add hB4.1
  have hS15 : IntegrableOn (fun t : ℝ ↦
      ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 + R_val ^ 2 +
        ‖dyadicJ1 M t‖ ^ 2 + ‖dyadicJ2 M t‖ ^ 2) (Set.Ioc a b) := hS14.add hB5.1
  have hS16 : IntegrableOn (fun t : ℝ ↦
      ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 + R_val ^ 2 +
        ‖dyadicJ1 M t‖ ^ 2 + ‖dyadicJ2 M t‖ ^ 2 +
        (2 * ‖dyadicJ3a M T₁ t‖ ^ 2 + 2 * ‖dyadicJ3b M T₁ t‖ ^ 2)) (Set.Ioc a b) := hS15.add hI6
  have hsum_intOn : IntegrableOn (fun t : ℝ ↦
      7 * (‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
        Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 +
        R_val ^ 2 + ‖dyadicJ1 M t‖ ^ 2 + ‖dyadicJ2 M t‖ ^ 2 +
        (2 * ‖dyadicJ3a M T₁ t‖ ^ 2 + 2 * ‖dyadicJ3b M T₁ t‖ ^ 2) +
        ‖dyadicJ4 M t‖ ^ 2)) (Set.Ioc a b) := (hS16.add hB7.1).const_mul 7
  rw [intervalIntegral.integral_of_le hab]
  calc ∫ t in Set.Ioc a b, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4
      ≤ ∫ t in Set.Ioc a b,
          7 * (‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2 +
            Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2 +
            R_val ^ 2 + ‖dyadicJ1 M t‖ ^ 2 + ‖dyadicJ2 M t‖ ^ 2 +
            (2 * ‖dyadicJ3a M T₁ t‖ ^ 2 + 2 * ‖dyadicJ3b M T₁ t‖ ^ 2) +
            ‖dyadicJ4 M t‖ ^ 2) :=
        integral_mono_ae hζ_intOn hsum_intOn
          (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
            dyadic_pointwise_bound hC_res hCχ hχ_bd hT₁ hM1 (hshell t ht).1 (hshell t ht).2 hdecomp)
    _ = 7 * ((∫ t in Set.Ioc a b, ‖headDiv M ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 2) +
          (∫ t in Set.Ioc a b, Cχ ^ 4 * ‖headDiv M ((1 / 2 : ℂ) - (t : ℂ) * I)‖ ^ 2) +
          (∫ _t in Set.Ioc a b, R_val ^ 2) +
          (∫ t in Set.Ioc a b, ‖dyadicJ1 M t‖ ^ 2) +
          (∫ t in Set.Ioc a b, ‖dyadicJ2 M t‖ ^ 2) +
          (2 * (∫ t in Set.Ioc a b, ‖dyadicJ3a M T₁ t‖ ^ 2) +
            2 * (∫ t in Set.Ioc a b, ‖dyadicJ3b M T₁ t‖ ^ 2)) +
          (∫ t in Set.Ioc a b, ‖dyadicJ4 M t‖ ^ 2)) := by
        rw [integral_const_mul, integral_add hS16 hB7.1, integral_add hS15 hI6,
          integral_add hS14 hB5.1, integral_add hS13 hB4.1, integral_add hS12 hI3,
          integral_add hI1 hI2, integral_add (hB6a.1.const_mul 2) (hB6b.1.const_mul 2),
          integral_const_mul, integral_const_mul, integral_const_mul]
    _ ≤ 7 * (C₁ * T₁ * (Real.log T₁) ^ 4 + C₂ * T₁ * (Real.log T₁) ^ 4 +
          C₃ * T₁ * (Real.log T₁) ^ 4 + C₄ * T₁ * (Real.log T₁) ^ 4 +
          C₅ * T₁ * (Real.log T₁) ^ 4 +
          (2 * (C₆a * T₁ * (Real.log T₁) ^ 4) + 2 * (C₆b * T₁ * (Real.log T₁) ^ 4)) +
          C₇ * T₁ * (Real.log T₁) ^ 4) := by
        have h4 : ∫ t in Set.Ioc a b, ‖dyadicJ1 M t‖ ^ 2 ≤ C₄ * T₁ * (Real.log T₁) ^ 4 := hB4.2
        have h5 : ∫ t in Set.Ioc a b, ‖dyadicJ2 M t‖ ^ 2 ≤ C₅ * T₁ * (Real.log T₁) ^ 4 := hB5.2
        have h6a : ∫ t in Set.Ioc a b, ‖dyadicJ3a M T₁ t‖ ^ 2 ≤
            C₆a * T₁ * (Real.log T₁) ^ 4 := hB6a.2
        have h6b : ∫ t in Set.Ioc a b, ‖dyadicJ3b M T₁ t‖ ^ 2 ≤
            C₆b * T₁ * (Real.log T₁) ^ 4 := hB6b.2
        have h7 : ∫ t in Set.Ioc a b, ‖dyadicJ4 M t‖ ^ 2 ≤ C₇ * T₁ * (Real.log T₁) ^ 4 := hB7.2
        linarith
    _ = C_all * T₁ * (Real.log T₁) ^ 4 := by dsimp only [C_all]; ring

theorem exists_integral_norm_riemannZeta_pow_four_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
      ∫ t in (-T)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤
        C * T * (Real.log T) ^ 4 := by
  obtain ⟨Cd, hCd, hdy⟩ := exists_dyadic_fourth_moment_le
  set f : ℝ → ℝ := fun t ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4
  have hf_cont : Continuous f :=
    ((continuous_iff_continuousAt.mpr fun t ↦ by
      have hne : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 1 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this
      exact ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * I)
        (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)).norm).pow 4
  have hf_nn : ∀ t : ℝ, 0 ≤ f t := fun _ ↦ by dsimp only [f]; positivity
  set M₀ : ℝ := ∫ t in (-2 : ℝ)..2, f t
  have hM₀_nn : 0 ≤ M₀ := intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ hf_nn t
  refine ⟨8 * (M₀ + 1) + 8 * Cd, by positivity, fun T hT ↦ ?_⟩
  have hlogT_ge : 1 / 2 ≤ Real.log T := by
    have h1 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) hT
    linarith [Real.log_two_gt_d9]
  have h1_le_log4 : 1 ≤ 16 * (Real.log T) ^ 4 := by
    have h := pow_le_pow_left₀ (by norm_num) hlogT_ge 4; norm_num at h; linarith
  set K : ℕ := Nat.log 2 ⌊T⌋₊
  have hfloor : 2 ≤ ⌊T⌋₊ := Nat.le_floor (by exact_mod_cast hT)
  have hK1 : 1 ≤ K := by
    have : 1 = Nat.log 2 2 := by decide
    rw [this]; exact Nat.log_mono_right hfloor
  have h2K_le : (2 : ℝ) ^ K ≤ T := by
    have h1 : 2 ^ K ≤ ⌊T⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have h2 : ((2 ^ K : ℕ) : ℝ) ≤ T := (Nat.cast_le.mpr h1).trans (Nat.floor_le (by linarith))
    simpa only [Nat.cast_pow, Nat.cast_ofNat] using h2
  have hT_lt : T < (2 : ℝ) ^ (K + 1) := by
    have h1 : ⌊T⌋₊ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) ⌊T⌋₊
    have h2 : (⌊T⌋₊ : ℝ) + 1 ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 := Nat.lt_floor_add_one T
    push_cast at h2; linarith
  have hsplit : ∫ t in (-T)..T, f t ≤
      M₀ + (∫ t in (2 : ℝ)..((2 : ℝ) ^ (K + 1)), f t) +
        (∫ t in (-((2 : ℝ) ^ (K + 1)))..(-2 : ℝ), f t) := by
    have hle1 : ∫ t in (-T)..T, f t ≤ ∫ t in (-((2 : ℝ) ^ (K + 1)))..((2 : ℝ) ^ (K + 1)), f t := by
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (K + 1) := by positivity
      rw [intervalIntegral.integral_of_le (by linarith),
        intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set
        (hf_cont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (Eventually.of_forall hf_nn)
        (Eventually.of_forall fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-((2 : ℝ) ^ (K + 1))) (-2) (μ := volume))
      (hf_cont.intervalIntegrable (-2) 2 (μ := volume))
    have hadd2 := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (-((2 : ℝ) ^ (K + 1))) 2 (μ := volume))
      (hf_cont.intervalIntegrable 2 ((2 : ℝ) ^ (K + 1)) (μ := volume))
    linarith
  have hpos_sum : ∀ n : ℕ, 1 ≤ n →
      ∫ t in (2 : ℝ)..((2 : ℝ) ^ n), f t =
        ∑ j ∈ Finset.Ico 1 n, ∫ t in ((2 : ℝ) ^ j)..((2 : ℝ) ^ (j + 1)), f t := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ico_succ_top hk, ← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hneg_sum : ∀ n : ℕ, 1 ≤ n →
      ∫ t in (-((2 : ℝ) ^ n))..(-2 : ℝ), f t =
        ∑ j ∈ Finset.Ico 1 n, ∫ t in (-((2 : ℝ) ^ (j + 1)))..(-((2 : ℝ) ^ j)), f t := fun n hn ↦ by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      rw [sum_Ico_succ_top hk, ← ih]
      rw [add_comm (∫ t in (-((2 : ℝ) ^ k))..(-2 : ℝ), f t)]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hf_cont.intervalIntegrable _ _) (hf_cont.intervalIntegrable _ _)).symm
  have hgeom_sum : ∑ j ∈ Finset.Ico 1 (K + 1), (2 : ℝ) ^ j ≤ 2 * (2 : ℝ) ^ K := by
    have hsub : ∑ j ∈ Finset.Ico 1 (K + 1), (2 : ℝ) ^ j ≤
        ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ j :=
      sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2) fun _ _ _ ↦ by positivity
    have hval : ∑ j ∈ Finset.range (K + 1), (2 : ℝ) ^ j = (2 : ℝ) ^ (K + 1) - 1 := by
      have := geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1) (K + 1); norm_num at this; exact this
    rw [hval, pow_succ] at hsub; linarith
  have hpos_bd : ∫ t in (2 : ℝ)..((2 : ℝ) ^ (K + 1)), f t ≤ 2 * Cd * T * (Real.log T) ^ 4 := by
    rw [hpos_sum (K + 1) (by omega)]
    calc ∑ j ∈ Finset.Ico 1 (K + 1), ∫ t in ((2 : ℝ) ^ j)..((2 : ℝ) ^ (j + 1)), f t
        ≤ ∑ j ∈ Finset.Ico 1 (K + 1), Cd * (2 : ℝ) ^ j * (Real.log T) ^ 4 := by
          refine sum_le_sum fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hjK : j ≤ K := by have := (Finset.mem_Ico.mp hj).2; omega
          have h2j_ge : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
            have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj1; simpa using h
          have h2j_le : (2 : ℝ) ^ j ≤ T :=
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjK).trans h2K_le
          have hdy_j := hdy ((2 : ℝ) ^ j) ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)) h2j_ge
            (by rw [pow_succ]; linarith) (fun t ht ↦ by
              have ht1 : (2 : ℝ) ^ j ≤ t := ht.1.le
              have ht2 : t ≤ 2 * (2 : ℝ) ^ j := by rw [pow_succ] at ht; linarith [ht.2]
              rw [abs_of_nonneg (by linarith)]; exact ⟨ht1, ht2⟩)
          have hlog_j : Real.log ((2 : ℝ) ^ j) ≤ Real.log T :=
            Real.log_le_log (by positivity) h2j_le
          have hlog_nn : 0 ≤ Real.log ((2 : ℝ) ^ j) := Real.log_nonneg (by linarith)
          exact hdy_j.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hlog_nn hlog_j 4) (by positivity))
      _ = Cd * (Real.log T) ^ 4 * ∑ j ∈ Finset.Ico 1 (K + 1), (2 : ℝ) ^ j := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
      _ ≤ Cd * (Real.log T) ^ 4 * (2 * (2 : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
      _ ≤ Cd * (Real.log T) ^ 4 * (2 * T) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * Cd * T * (Real.log T) ^ 4 := by ring
  have hneg_bd : ∫ t in (-((2 : ℝ) ^ (K + 1)))..(-2 : ℝ), f t ≤ 2 * Cd * T * (Real.log T) ^ 4 := by
    rw [hneg_sum (K + 1) (by omega)]
    calc ∑ j ∈ Finset.Ico 1 (K + 1), ∫ t in (-((2 : ℝ) ^ (j + 1)))..(-((2 : ℝ) ^ j)), f t
        ≤ ∑ j ∈ Finset.Ico 1 (K + 1), Cd * (2 : ℝ) ^ j * (Real.log T) ^ 4 := by
          refine sum_le_sum fun j hj ↦ ?_
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hjK : j ≤ K := by have := (Finset.mem_Ico.mp hj).2; omega
          have h2j_ge : (2 : ℝ) ≤ (2 : ℝ) ^ j := by
            have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj1; simpa using h
          have h2j_le : (2 : ℝ) ^ j ≤ T :=
            (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hjK).trans h2K_le
          have hdy_j := hdy ((2 : ℝ) ^ j) (-((2 : ℝ) ^ (j + 1))) (-((2 : ℝ) ^ j)) h2j_ge
            (by rw [pow_succ]; linarith) (fun t ht ↦ by
              have ht1 : -(2 * (2 : ℝ) ^ j) ≤ t := by rw [pow_succ] at ht; linarith [ht.1]
              have ht2 : t ≤ -((2 : ℝ) ^ j) := ht.2
              rw [abs_of_nonpos (by linarith)]; exact ⟨by linarith, by linarith⟩)
          have hlog_j : Real.log ((2 : ℝ) ^ j) ≤ Real.log T :=
            Real.log_le_log (by positivity) h2j_le
          have hlog_nn : 0 ≤ Real.log ((2 : ℝ) ^ j) := Real.log_nonneg (by linarith)
          exact hdy_j.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ hlog_nn hlog_j 4) (by positivity))
      _ = Cd * (Real.log T) ^ 4 * ∑ j ∈ Finset.Ico 1 (K + 1), (2 : ℝ) ^ j := by
          rw [mul_sum]; refine sum_congr rfl fun _ _ ↦ by ring
      _ ≤ Cd * (Real.log T) ^ 4 * (2 * (2 : ℝ) ^ K) :=
          mul_le_mul_of_nonneg_left hgeom_sum (by positivity)
      _ ≤ Cd * (Real.log T) ^ 4 * (2 * T) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 2 * Cd * T * (Real.log T) ^ 4 := by ring
  have hM0_bd : M₀ ≤ 8 * (M₀ + 1) * T * (Real.log T) ^ 4 := by
    calc M₀ = M₀ * 1 := (mul_one M₀).symm
      _ ≤ (M₀ + 1) * (16 * (Real.log T) ^ 4) :=
          mul_le_mul (by linarith) h1_le_log4 zero_le_one (by linarith)
      _ = 8 * (M₀ + 1) * 2 * (Real.log T) ^ 4 := by ring
      _ ≤ 8 * (M₀ + 1) * T * (Real.log T) ^ 4 := by gcongr
  calc ∫ t in (-T)..T, f t
      ≤ M₀ + (∫ t in (2 : ℝ)..((2 : ℝ) ^ (K + 1)), f t) +
          (∫ t in (-((2 : ℝ) ^ (K + 1)))..(-2 : ℝ), f t) := hsplit
    _ ≤ 8 * (M₀ + 1) * T * (Real.log T) ^ 4 + 2 * Cd * T * (Real.log T) ^ 4 +
          2 * Cd * T * (Real.log T) ^ 4 := by linarith
    _ ≤ (8 * (M₀ + 1) + 8 * Cd) * T * (Real.log T) ^ 4 := by
        have hnn : 0 ≤ Cd * T * (Real.log T) ^ 4 := by positivity
        linarith
end FourthMomentRZ

theorem fourth_moment : Ingham.H2 := by
  obtain ⟨C, hC, hbound⟩ := FourthMomentRZ.exists_integral_norm_riemannZeta_pow_four_le
  refine ⟨C, hC, fun T hT ↦ ?_⟩
  have hT_nonneg : 0 ≤ T := by linarith
  have hcont : Continuous (fun t : ℝ ↦ ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4) :=
    ((continuous_iff_continuousAt.mpr fun t ↦ by
      have hne : (1 / 2 : ℂ) + (t : ℂ) * I ≠ 1 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this
      exact ContinuousAt.comp (g := riemannZeta) (f := fun u : ℝ ↦ (1 / 2 : ℂ) + (u : ℂ) * I)
        (differentiableAt_riemannZeta hne).continuousAt (by fun_prop)).norm).pow 4
  have hle : ∫ t in (0 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 ≤
      ∫ t in (-T)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 := by
    rw [intervalIntegral.integral_of_le hT_nonneg,
      intervalIntegral.integral_of_le (by linarith : -T ≤ T)]
    exact setIntegral_mono_set
      (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩)
  have hcongr : (∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + I * (t : ℂ))‖ ^ 4) =
      ∫ t in (0 : ℝ)..T, ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)‖ ^ 4 := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [mul_comm I (t : ℂ)]
  rw [hcongr]
  exact hle.trans (hbound T hT)
end FourthMoment

namespace WeylSubconvexity

open Complex Real Filter Set Finset

private noncomputable def e1 (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

lemma norm_e1 (x : ℝ) : ‖e1 x‖ = 1 := by
  unfold e1
  rw [Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [hre, Real.exp_zero]

lemma e1_add (x y : ℝ) : e1 (x + y) = e1 x * e1 y := by
  unfold e1
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e1_sub (x y : ℝ) : e1 (x - y) = e1 x / e1 y := by
  unfold e1
  rw [← Complex.exp_sub]
  congr 1
  push_cast
  ring

lemma e1_neg (x : ℝ) : e1 (-x) = starRingEnd ℂ (e1 x) := by
  unfold e1
  rw [← Complex.exp_conj]
  congr 1
  simp [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]

lemma e1_int (k : ℤ) : e1 (k : ℝ) = 1 := by
  unfold e1
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((k : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e1_sub_int (x : ℝ) (k : ℤ) : e1 (x - k) = e1 x := by
  rw [e1_sub, e1_int, div_one]

lemma nat_cpow_neg_I_mul (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(Complex.I * (t : ℂ))) = e1 (-(t / (2 * Real.pi)) * Real.log n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  rw [Complex.cpow_def_of_ne_zero hn_ne, ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
  unfold e1
  congr 1
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  push_cast
  field_simp [hpi]

lemma nat_cpow_neg_half_add_I_mul (n : ℕ) (hn : 1 ≤ n) (t : ℝ) :
    (n : ℂ) ^ (-(1 / 2 + Complex.I * (t : ℂ))) =
      (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * e1 (-(t / (2 * Real.pi)) * Real.log n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  have hexp : -(1 / 2 + Complex.I * (t : ℂ)) = ((-(1 / 2 : ℝ) : ℝ) : ℂ) + -(Complex.I * (t : ℂ)) := by
    push_cast; ring
  rw [hexp, Complex.cpow_add _ _ hn_ne, nat_cpow_neg_I_mul n hn t,
    ← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le]

/- ### 1. Kusmin-Landau First-Derivative Exponential Sum Bound -/

private noncomputable def cotWeight (θ : ℝ) : ℂ :=
  -(1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) : ℝ) : ℂ)

lemma cotWeight_mul_e1_sub_one {θ : ℝ} (hs : Real.sin (Real.pi * θ) ≠ 0) :
    cotWeight θ * (e1 θ - 1) = 1 := by
  unfold cotWeight e1
  have he : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ)) =
      ((Real.cos (2 * Real.pi * θ) : ℝ) : ℂ) + ((Real.sin (2 * Real.pi * θ) : ℝ) : ℂ) * Complex.I := by
    have h1 : 2 * (Real.pi : ℂ) * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin]
  rw [he]
  have hcos2 : Real.cos (2 * Real.pi * θ) =
      Real.cos (Real.pi * θ) ^ 2 - Real.sin (Real.pi * θ) ^ 2 := by
    rw [show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring, Real.cos_two_mul']
  have hsin2 : Real.sin (2 * Real.pi * θ) =
      2 * Real.sin (Real.pi * θ) * Real.cos (Real.pi * θ) := by
    rw [show 2 * Real.pi * θ = 2 * (Real.pi * θ) by ring, Real.sin_two_mul]
  rw [hcos2, hsin2]
  have hpyth0 : ((Real.cos (Real.pi * θ) : ℝ) : ℂ) ^ 2 + ((Real.sin (Real.pi * θ) : ℝ) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (Real.pi * θ)
  have hsC0 : ((Real.sin (Real.pi * θ) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hs
  set c : ℂ := (Real.cos (Real.pi * θ) : ℂ)
  set s : ℂ := (Real.sin (Real.pi * θ) : ℂ)
  rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow,
    Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  change (-(1 / 2 : ℂ) - Complex.I / 2 * (c / s)) * ((c ^ 2 - s ^ 2) + 2 * s * c * Complex.I - 1) = 1
  have h1 : -(1 / 2 : ℂ) - Complex.I / 2 * (c / s) = (-s - Complex.I * c) / (2 * s) := by
    field_simp [hsC0]
  have hnum : (-s - Complex.I * c) * ((c ^ 2 - s ^ 2) + 2 * s * c * Complex.I - 1) = 2 * s := by
    linear_combination (s - Complex.I * c) * hpyth0 + (-2 * s * c ^ 2) * Complex.I_sq
  rw [h1, div_mul_eq_mul_div, hnum, div_self (mul_ne_zero two_ne_zero hsC0)]

lemma sin_pi_ge_two_mul_of_mem {θ δ : ℝ} (hδ0 : 0 < δ) (hlo : δ ≤ θ) (hhi : θ ≤ 1 - δ) :
    2 * δ ≤ Real.sin (Real.pi * θ) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  by_cases hhalf : θ ≤ 1 / 2
  · have h1 : 0 ≤ Real.pi * θ := by nlinarith
    have h2 : Real.pi * θ ≤ Real.pi / 2 := by nlinarith
    have hsin := Real.mul_le_sin h1 h2
    have hval : 2 / Real.pi * (Real.pi * θ) = 2 * θ := by field_simp [hpi.ne']
    rw [hval] at hsin
    linarith
  · push Not at hhalf
    have h1 : 0 ≤ Real.pi * (1 - θ) := by nlinarith
    have h2 : Real.pi * (1 - θ) ≤ Real.pi / 2 := by nlinarith
    have hsin := Real.mul_le_sin h1 h2
    have hval : 2 / Real.pi * (Real.pi * (1 - θ)) = 2 * (1 - θ) := by field_simp [hpi.ne']
    rw [hval] at hsin
    have heq : Real.sin (Real.pi * θ) = Real.sin (Real.pi * (1 - θ)) := by
      rw [show Real.pi * (1 - θ) = Real.pi - Real.pi * θ by ring, Real.sin_pi_sub]
    rw [heq]
    linarith

lemma abs_cot_pi_le {θ δ : ℝ} (hδ0 : 0 < δ) (hlo : δ ≤ θ) (hhi : θ ≤ 1 - δ) :
    |Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ)| ≤ 1 / (2 * δ) := by
  have hsin : 2 * δ ≤ Real.sin (Real.pi * θ) := sin_pi_ge_two_mul_of_mem hδ0 hlo hhi
  have hsin_pos : 0 < Real.sin (Real.pi * θ) := by linarith
  rw [abs_div, abs_of_pos hsin_pos]
  calc |Real.cos (Real.pi * θ)| / Real.sin (Real.pi * θ)
      ≤ 1 / Real.sin (Real.pi * θ) :=
        div_le_div_of_nonneg_right (Real.abs_cos_le_one _) hsin_pos.le
    _ ≤ 1 / (2 * δ) :=
        div_le_div_of_nonneg_left zero_le_one (by linarith) hsin

lemma cot_pi_antitone {x y : ℝ} (hx0 : 0 < x) (hy1 : y < 1) (hxy : x ≤ y) :
    Real.cos (Real.pi * y) / Real.sin (Real.pi * y) ≤
      Real.cos (Real.pi * x) / Real.sin (Real.pi * x) := by
  have hpi := Real.pi_pos
  have hsx : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  have hsy : 0 < Real.sin (Real.pi * y) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  rw [div_le_div_iff₀ hsy hsx]
  have hdiff : Real.cos (Real.pi * x) * Real.sin (Real.pi * y) -
      Real.cos (Real.pi * y) * Real.sin (Real.pi * x) =
      Real.sin (Real.pi * (y - x)) := by
    rw [show Real.pi * (y - x) = Real.pi * y - Real.pi * x by ring, Real.sin_sub]
    ring
  have hsin_nn : 0 ≤ Real.sin (Real.pi * (y - x)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
  linarith

lemma norm_cotWeight_le {θ δ : ℝ} (hδ0 : 0 < δ) (hlo : δ ≤ θ) (hhi : θ ≤ 1 - δ) :
    ‖cotWeight θ‖ ≤ 1 / 2 + 1 / (4 * δ) := by
  unfold cotWeight
  have htri : ‖-(1 / 2 : ℂ) - (Complex.I / 2) *
      ((Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) : ℝ) : ℂ)‖ ≤
      ‖-(1 / 2 : ℂ)‖ + ‖(Complex.I / 2) *
      ((Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) : ℝ) : ℂ)‖ := norm_sub_le _ _
  have h1 : ‖-(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  have h2 : ‖(Complex.I / 2) * ((Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ) : ℝ) : ℂ)‖ =
      (1 / 2) * |Real.cos (Real.pi * θ) / Real.sin (Real.pi * θ)| := by
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs]
  have hcot := abs_cot_pi_le hδ0 hlo hhi
  have hhalve : (1 / 2 : ℝ) * (1 / (2 * δ)) = 1 / (4 * δ) := by ring
  linarith

lemma norm_cotWeight_sub (x y : ℝ) :
    ‖cotWeight x - cotWeight y‖ =
      (1 / 2) * |Real.cos (Real.pi * x) / Real.sin (Real.pi * x) -
        Real.cos (Real.pi * y) / Real.sin (Real.pi * y)| := by
  unfold cotWeight
  have h : (-(1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos (Real.pi * x) / Real.sin (Real.pi * x) : ℝ) : ℂ)) -
      (-(1 / 2 : ℂ) - (Complex.I / 2) * ((Real.cos (Real.pi * y) / Real.sin (Real.pi * y) : ℝ) : ℂ)) =
      -(Complex.I / 2) * (((Real.cos (Real.pi * x) / Real.sin (Real.pi * x) -
        Real.cos (Real.pi * y) / Real.sin (Real.pi * y) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [h, norm_mul, norm_neg, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs]

lemma sum_by_parts_e1 (f : ℕ → ℝ) (w : ℕ → ℂ) (M b : ℕ) (hMb : M < b)
    (hw : ∀ n ∈ Finset.Ico M b, e1 (f n) = w n * (e1 (f (n + 1)) - e1 (f n))) :
    ∑ n ∈ Finset.Ico M b, e1 (f n) =
      w (b - 1) * e1 (f b) - w M * e1 (f M) -
        ∑ n ∈ Finset.Ico M (b - 1), (w (n + 1) - w n) * e1 (f (n + 1)) := by
  induction b, hMb using Nat.le_induction with
  | base =>
    simp only [Nat.succ_sub_one, Finset.Ico_self, Finset.sum_empty, sub_zero]
    rw [show Finset.Ico M M.succ = {M} by ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega,
      Finset.sum_singleton]
    have hbase := hw M (Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self M⟩)
    linear_combination hbase
  | succ k hk ih =>
    have hsplit : Finset.Ico M (k + 1) = insert k (Finset.Ico M k) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hsplit2 : Finset.Ico M k = insert (k - 1) (Finset.Ico M (k - 1)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.add_sub_cancel]
    rw [ih (fun n hn => hw n (by simp only [Finset.mem_Ico] at hn ⊢; omega))]
    rw [hsplit2, Finset.sum_insert (by simp)]
    have hk_eq : e1 (f k) = w k * (e1 (f (k + 1)) - e1 (f k)) :=
      hw k (by simp only [Finset.mem_Ico]; omega)
    have hkm1 : k - 1 + 1 = k := by omega
    rw [hkm1]
    linear_combination hk_eq

lemma sum_abs_diff_monotone {M b : ℕ} (hMb : M < b) (g : ℕ → ℝ)
    (hmono : (∀ n, M ≤ n → n + 1 < b → g n ≤ g (n + 1)) ∨
      (∀ n, M ≤ n → n + 1 < b → g (n + 1) ≤ g n)) :
    ∑ n ∈ Finset.Ico M (b - 1), |g (n + 1) - g n| = |g (b - 1) - g M| := by
  rcases hmono with hinc | hdec
  · have hpos : ∀ n ∈ Finset.Ico M (b - 1), |g (n + 1) - g n| = g (n + 1) - g n := by
      intro n hn
      simp only [Finset.mem_Ico] at hn
      exact abs_of_nonneg (sub_nonneg.mpr (hinc n hn.1 (by omega)))
    rw [Finset.sum_congr rfl hpos]
    have htele : ∑ n ∈ Finset.Ico M (b - 1), (g (n + 1) - g n) = g (b - 1) - g M := by
      clear hpos
      induction b, hMb using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hsplit : Finset.Ico M k = insert (k - 1) (Finset.Ico M (k - 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [Nat.add_sub_cancel, hsplit, Finset.sum_insert (by simp)]
        rw [ih (fun n hn1 hn2 => hinc n hn1 (by omega))]
        have : k - 1 + 1 = k := by omega
        rw [this]; ring
    rw [htele, abs_of_nonneg]
    have hle : g M ≤ g (b - 1) := by
      clear hpos htele
      induction b, hMb using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Nat.add_sub_cancel]
        have := ih (fun n hn1 hn2 => hinc n hn1 (by omega))
        have hstep := hinc (k - 1) (by omega) (by omega)
        have hk1 : k - 1 + 1 = k := by omega
        rw [hk1] at hstep
        linarith
    linarith
  · have hneg : ∀ n ∈ Finset.Ico M (b - 1), |g (n + 1) - g n| = g n - g (n + 1) := by
      intro n hn
      simp only [Finset.mem_Ico] at hn
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr (hdec n hn.1 (by omega)))
    rw [Finset.sum_congr rfl hneg]
    have htele : ∑ n ∈ Finset.Ico M (b - 1), (g n - g (n + 1)) = g M - g (b - 1) := by
      clear hneg
      induction b, hMb using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hsplit : Finset.Ico M k = insert (k - 1) (Finset.Ico M (k - 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [Nat.add_sub_cancel, hsplit, Finset.sum_insert (by simp)]
        rw [ih (fun n hn1 hn2 => hdec n hn1 (by omega))]
        have : k - 1 + 1 = k := by omega
        rw [this]; ring
    rw [htele, abs_sub_comm, abs_of_nonneg]
    have hle : g (b - 1) ≤ g M := by
      clear hneg htele
      induction b, hMb using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Nat.add_sub_cancel]
        have := ih (fun n hn1 hn2 => hdec n hn1 (by omega))
        have hstep := hdec (k - 1) (by omega) (by omega)
        have hk1 : k - 1 + 1 = k := by omega
        rw [hk1] at hstep
        linarith
    linarith

theorem kusmin_landau (f : ℕ → ℝ) (M b : ℕ) (k : ℤ) (δ : ℝ) (hδ0 : 0 < δ)
    (hmem : ∀ n ∈ Finset.Ico M b, δ ≤ f (n + 1) - f n - k ∧ f (n + 1) - f n - k ≤ 1 - δ)
    (hmono : (∀ n, M ≤ n → n + 1 < b → f (n + 1) - f n ≤ f (n + 2) - f (n + 1)) ∨
      (∀ n, M ≤ n → n + 1 < b → f (n + 2) - f (n + 1) ≤ f (n + 1) - f n)) :
    ‖∑ n ∈ Finset.Ico M b, e1 (f n)‖ ≤ 1 + 1 / δ := by
  by_cases hMb : M < b
  · set θ : ℕ → ℝ := fun n => f (n + 1) - f n - k
    set w : ℕ → ℂ := fun n => cotWeight (θ n)
    have hw : ∀ n ∈ Finset.Ico M b, e1 (f n) = w n * (e1 (f (n + 1)) - e1 (f n)) := by
      intro n hn
      have hlo := (hmem n hn).1
      have hhi := (hmem n hn).2
      have hsin : Real.sin (Real.pi * θ n) ≠ 0 := by
        have := sin_pi_ge_two_mul_of_mem hδ0 hlo hhi
        linarith
      have h1 : e1 (f (n + 1)) - e1 (f n) = e1 (f n) * (e1 (θ n) - 1) := by
        rw [mul_sub, mul_one, ← e1_add]
        have : f n + θ n = f (n + 1) - k := by dsimp [θ]; ring
        rw [this, e1_sub_int]
      rw [h1, ← mul_assoc, mul_comm (w n) (e1 (f n)), mul_assoc, cotWeight_mul_e1_sub_one hsin,
        mul_one]
    rw [sum_by_parts_e1 f w M b hMb hw]
    have hM_mem : M ∈ Finset.Ico M b := by simp [hMb]
    have hb1_mem : b - 1 ∈ Finset.Ico M b := by simp only [Finset.mem_Ico]; omega
    have htri1 : ‖w (b - 1) * e1 (f b) - w M * e1 (f M) -
        ∑ n ∈ Finset.Ico M (b - 1), (w (n + 1) - w n) * e1 (f (n + 1))‖ ≤
        ‖w (b - 1)‖ + ‖w M‖ + ∑ n ∈ Finset.Ico M (b - 1), ‖w (n + 1) - w n‖ := by
      have h1 := norm_sub_le (w (b - 1) * e1 (f b) - w M * e1 (f M))
        (∑ n ∈ Finset.Ico M (b - 1), (w (n + 1) - w n) * e1 (f (n + 1)))
      have h2 := norm_sub_le (w (b - 1) * e1 (f b)) (w M * e1 (f M))
      have h3 : ‖∑ n ∈ Finset.Ico M (b - 1), (w (n + 1) - w n) * e1 (f (n + 1))‖ ≤
          ∑ n ∈ Finset.Ico M (b - 1), ‖w (n + 1) - w n‖ := by
        refine (norm_sum_le _ _).trans_eq ?_
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [norm_mul, norm_e1, mul_one]
      rw [norm_mul, norm_e1, mul_one, norm_mul, norm_e1, mul_one] at h2
      linarith
    set g : ℕ → ℝ := fun n => Real.cos (Real.pi * θ n) / Real.sin (Real.pi * θ n)
    have hsum_eq : ∑ n ∈ Finset.Ico M (b - 1), ‖w (n + 1) - w n‖ =
        (1 / 2) * ∑ n ∈ Finset.Ico M (b - 1), |g (n + 1) - g n| := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      exact norm_cotWeight_sub (θ (n + 1)) (θ n)
    have hg_mono : (∀ n, M ≤ n → n + 1 < b → g n ≤ g (n + 1)) ∨
        (∀ n, M ≤ n → n + 1 < b → g (n + 1) ≤ g n) := by
      rcases hmono with hinc | hdec
      · right
        intro n hn1 hn2
        have hn_mem : n ∈ Finset.Ico M b := by simp only [Finset.mem_Ico]; omega
        have hn1_mem : n + 1 ∈ Finset.Ico M b := by simp only [Finset.mem_Ico]; omega
        exact cot_pi_antitone (by linarith [(hmem n hn_mem).1]) (by linarith [(hmem (n + 1) hn1_mem).2])
          (by dsimp [θ]; linarith [hinc n hn1 hn2])
      · left
        intro n hn1 hn2
        have hn_mem : n ∈ Finset.Ico M b := by simp only [Finset.mem_Ico]; omega
        have hn1_mem : n + 1 ∈ Finset.Ico M b := by simp only [Finset.mem_Ico]; omega
        exact cot_pi_antitone (by linarith [(hmem (n + 1) hn1_mem).1]) (by linarith [(hmem n hn_mem).2])
          (by dsimp [θ]; linarith [hdec n hn1 hn2])
    have htele := sum_abs_diff_monotone hMb g hg_mono
    have hg_M : |g M| ≤ 1 / (2 * δ) :=
      abs_cot_pi_le hδ0 (hmem M hM_mem).1 (hmem M hM_mem).2
    have hg_b1 : |g (b - 1)| ≤ 1 / (2 * δ) :=
      abs_cot_pi_le hδ0 (hmem (b - 1) hb1_mem).1 (hmem (b - 1) hb1_mem).2
    have hdiff_le : |g (b - 1) - g M| ≤ 1 / δ := by
      have := abs_sub (g (b - 1)) (g M)
      have h2 : 1 / (2 * δ) + 1 / (2 * δ) = 1 / δ := by ring
      linarith
    have hw_M : ‖w M‖ ≤ 1 / 2 + 1 / (4 * δ) :=
      norm_cotWeight_le hδ0 (hmem M hM_mem).1 (hmem M hM_mem).2
    have hw_b1 : ‖w (b - 1)‖ ≤ 1 / 2 + 1 / (4 * δ) :=
      norm_cotWeight_le hδ0 (hmem (b - 1) hb1_mem).1 (hmem (b - 1) hb1_mem).2
    rw [hsum_eq, htele] at htri1
    have h4 : 1 / (4 * δ) + 1 / (4 * δ) + (1 / 2) * (1 / δ) = 1 / δ := by ring
    linarith
  · have hemp : Finset.Ico M b = ∅ := Finset.Ico_eq_empty hMb
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity

/- ### 2. van der Corput Second-Derivative Bound (Purely Discrete) -/

lemma filter_monotone_eq_Ico {M b : ℕ} (hMb : M ≤ b) {g : ℕ → ℝ}
    (hg : ∀ m n, M ≤ m → m ≤ n → n < b → g m ≤ g n)
    {P : ℝ → Prop} [DecidablePred P]
    (hconv : ∀ x y z, P x → P z → x ≤ y → y ≤ z → P y) :
    ∃ a c, M ≤ a ∧ a ≤ c ∧ c ≤ b ∧
      (Finset.Ico M b).filter (fun n => P (g n)) = Finset.Ico a c := by
  set S := (Finset.Ico M b).filter (fun n => P (g n))
  by_cases hne : S.Nonempty
  · refine ⟨S.min' hne, S.max' hne + 1, ?_, ?_, ?_, ?_⟩
    · exact (Finset.mem_Ico.mp (Finset.mem_filter.mp (S.min'_mem hne)).1).1
    · exact Nat.le_succ_of_le (S.min'_le _ (S.max'_mem hne))
    · exact Nat.succ_le_of_lt (Finset.mem_Ico.mp (Finset.mem_filter.mp (S.max'_mem hne)).1).2
    · ext n
      simp only [S, Finset.mem_filter, Finset.mem_Ico]
      constructor
      · intro hn
        have hnS : n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hn.1, hn.2⟩
        exact ⟨S.min'_le n hnS, Nat.lt_succ_of_le (S.le_max' n hnS)⟩
      · intro hn
        have hmin := Finset.mem_filter.mp (S.min'_mem hne)
        have hmax := Finset.mem_filter.mp (S.max'_mem hne)
        have hminI := Finset.mem_Ico.mp hmin.1
        have hmaxI := Finset.mem_Ico.mp hmax.1
        have hMn : M ≤ n := le_trans hminI.1 hn.1
        have hnb : n < b := lt_of_le_of_lt (Nat.le_of_lt_succ hn.2) hmaxI.2
        refine ⟨⟨hMn, hnb⟩, hconv (g (S.min' hne)) (g n) (g (S.max' hne)) hmin.2 hmax.2 ?_ ?_⟩
        · exact hg _ _ hminI.1 hn.1 hnb
        · exact hg _ _ hMn (Nat.le_of_lt_succ hn.2) hmaxI.2
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    exact ⟨M, M, le_rfl, le_rfl, hMb, by rw [hne, Finset.Ico_self]⟩

lemma diff_ge_mul_of_step {M b : ℕ} {g : ℕ → ℝ} {lam : ℝ}
    (hstep : ∀ n, M ≤ n → n + 1 < b → lam ≤ g (n + 1) - g n) :
    ∀ m n, M ≤ m → m ≤ n → n < b → ((n - m : ℕ) : ℝ) * lam ≤ g n - g m := by
  intro m n hMm hmn hnb
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have h1 := ih (by omega)
    have h2 := hstep k (by omega) hnb
    have hcast : ((k + 1 - m : ℕ) : ℝ) = ((k - m : ℕ) : ℝ) + 1 := by
      have : k + 1 - m = (k - m) + 1 := by omega
      rw [this]; push_cast; ring
    rw [hcast]
    linarith

lemma van_der_corput_k2_inc (f : ℕ → ℝ) (M b : ℕ) (lam L : ℝ)
    (hlam : 0 < lam) (hL : 0 ≤ L)
    (hstep : ∀ n, M ≤ n → n + 1 < b → lam ≤ (f (n + 2) - f (n + 1)) - (f (n + 1) - f n))
    (hspan : M < b → (f b - f (b - 1)) - (f (M + 1) - f M) ≤ L) :
    ‖∑ n ∈ Finset.Ico M b, e1 (f n)‖ ≤ (L + 2) * (13 + 5 / Real.sqrt lam) := by
  by_cases hMb : M < b
  · set Δ : ℕ → ℝ := fun n => f (n + 1) - f n
    have hΔ_mono : ∀ m n, M ≤ m → m ≤ n → n < b → Δ m ≤ Δ n := by
      intro m n hMm hmn hnb
      have h := diff_ge_mul_of_step (g := Δ) hstep m n hMm hmn hnb
      have hnn : 0 ≤ ((n - m : ℕ) : ℝ) * lam := by positivity
      linarith
    set kmin : ℤ := ⌊Δ M + 1 / 2⌋
    set kmax : ℤ := ⌊Δ (b - 1) + 1 / 2⌋
    have hkm_le : kmin ≤ kmax :=
      Int.floor_mono (by linarith [hΔ_mono M (b - 1) le_rfl (by omega) (by omega)])
    have hpart : ∑ n ∈ Finset.Ico M b, e1 (f n) =
        ∑ k ∈ Finset.Icc kmin kmax,
          ∑ n ∈ (Finset.Ico M b).filter (fun n => ⌊Δ n + 1 / 2⌋ = k), e1 (f n) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.Ico M b) (t := Finset.Icc kmin kmax)
        (g := fun n => ⌊Δ n + 1 / 2⌋)]
      intro n hn
      simp only [Finset.mem_Ico] at hn
      simp only [Finset.mem_Icc]
      exact ⟨Int.floor_mono (by linarith [hΔ_mono M n le_rfl hn.1 hn.2]),
        Int.floor_mono (by linarith [hΔ_mono n (b - 1) hn.1 (by omega) (by omega)])⟩
    set δ : ℝ := min (1 / 4) (Real.sqrt lam / 2)
    have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
    have hδ_le_sqrt : δ ≤ Real.sqrt lam / 2 := min_le_right _ _
    have hfiber : ∀ k ∈ Finset.Icc kmin kmax,
        ‖∑ n ∈ (Finset.Ico M b).filter (fun n => ⌊Δ n + 1 / 2⌋ = k), e1 (f n)‖ ≤
          13 + 5 / Real.sqrt lam := by
      intro k _
      set Sk := (Finset.Ico M b).filter (fun n => ⌊Δ n + 1 / 2⌋ = k)
      set S_lo := (Finset.Ico M b).filter (fun n => ⌊Δ n + 1 / 2⌋ = k ∧ Δ n ≤ (k : ℝ) - δ)
      set S_mid := (Finset.Ico M b).filter
        (fun n => ⌊Δ n + 1 / 2⌋ = k ∧ (k : ℝ) - δ < Δ n ∧ Δ n < (k : ℝ) + δ)
      set S_hi := (Finset.Ico M b).filter (fun n => ⌊Δ n + 1 / 2⌋ = k ∧ (k : ℝ) + δ ≤ Δ n)
      have hSk_eq : ∑ n ∈ Sk, e1 (f n) =
          (∑ n ∈ S_lo, e1 (f n)) + (∑ n ∈ S_mid, e1 (f n)) + ∑ n ∈ S_hi, e1 (f n) := by
        have hd1 : Disjoint S_lo S_mid := by
          rw [Finset.disjoint_filter]; intro n _ h1 h2; linarith
        have hd2 : Disjoint (S_lo ∪ S_mid) S_hi := by
          rw [Finset.disjoint_left]; intro n h1 h2
          simp only [S_lo, S_mid, S_hi, Finset.mem_union, Finset.mem_filter] at h1 h2
          rcases h1 with h1 | h1 <;> linarith
        have hunion : Sk = (S_lo ∪ S_mid) ∪ S_hi := by
          ext n
          simp only [Sk, S_lo, S_mid, S_hi, Finset.mem_union, Finset.mem_filter]
          constructor
          · intro ⟨hn, hk⟩
            by_cases h1 : Δ n ≤ (k : ℝ) - δ
            · exact Or.inl (Or.inl ⟨hn, hk, h1⟩)
            · by_cases h2 : (k : ℝ) + δ ≤ Δ n
              · exact Or.inr ⟨hn, hk, h2⟩
              · exact Or.inl (Or.inr ⟨hn, hk, by linarith, by linarith⟩)
          · rintro ((⟨hn, hk, _⟩ | ⟨hn, hk, _⟩) | ⟨hn, hk, _⟩) <;> exact ⟨hn, hk⟩
        rw [hunion, Finset.sum_union hd2, Finset.sum_union hd1]
      -- Bound S_lo via Kusmin-Landau with integer shift k - 1
      have hlo_bd : ‖∑ n ∈ S_lo, e1 (f n)‖ ≤ 1 + 1 / δ := by
        obtain ⟨a, c, hMa, hac, hcb, hIco⟩ := filter_monotone_eq_Ico hMb.le hΔ_mono
          (P := fun x => ⌊x + 1 / 2⌋ = k ∧ x ≤ (k : ℝ) - δ)
          (fun x y z hx hz hxy hyz => by
            refine ⟨le_antisymm ?_ ?_, le_trans hyz hz.2⟩
            · rw [← hz.1]; exact Int.floor_mono (by linarith)
            · rw [← hx.1]; exact Int.floor_mono (by linarith))
        change ‖∑ n ∈ (Finset.Ico M b).filter (fun n => ⌊Δ n + 1 / 2⌋ = k ∧ Δ n ≤ (k : ℝ) - δ), e1 (f n)‖ ≤ _
        rw [hIco]
        refine kusmin_landau f a c (k - 1) δ hδ_pos ?_ (Or.inl fun n hn1 hn2 => ?_)
        · intro n hn
          have hn' : n ∈ (Finset.Ico M b).filter (fun n => ⌊Δ n + 1 / 2⌋ = k ∧ Δ n ≤ (k : ℝ) - δ) := by
            rw [hIco]; exact hn
          have ⟨_, hk, hle⟩ := Finset.mem_filter.mp hn'
          have hfl : (k : ℝ) ≤ Δ n + 1 / 2 := by rw [← hk]; exact Int.floor_le _
          push_cast
          constructor <;> dsimp [Δ] at hfl hle ⊢ <;> linarith
        · exact hΔ_mono n (n + 1) (by omega) (by omega) (by omega)
      -- Bound S_hi via Kusmin-Landau with integer shift k
      have hhi_bd : ‖∑ n ∈ S_hi, e1 (f n)‖ ≤ 1 + 1 / δ := by
        obtain ⟨a, c, hMa, hac, hcb, hIco⟩ := filter_monotone_eq_Ico hMb.le hΔ_mono
          (P := fun x => ⌊x + 1 / 2⌋ = k ∧ (k : ℝ) + δ ≤ x)
          (fun x y z hx hz hxy hyz => by
            refine ⟨le_antisymm ?_ ?_, le_trans hx.2 hxy⟩
            · rw [← hz.1]; exact Int.floor_mono (by linarith)
            · rw [← hx.1]; exact Int.floor_mono (by linarith))
        change ‖∑ n ∈ (Finset.Ico M b).filter (fun n => ⌊Δ n + 1 / 2⌋ = k ∧ (k : ℝ) + δ ≤ Δ n), e1 (f n)‖ ≤ _
        rw [hIco]
        refine kusmin_landau f a c k δ hδ_pos ?_ (Or.inl fun n hn1 hn2 => ?_)
        · intro n hn
          have hn' : n ∈ (Finset.Ico M b).filter (fun n => ⌊Δ n + 1 / 2⌋ = k ∧ (k : ℝ) + δ ≤ Δ n) := by
            rw [hIco]; exact hn
          have ⟨_, hk, hge⟩ := Finset.mem_filter.mp hn'
          have hlt : Δ n + 1 / 2 < (k : ℝ) + 1 := by
            have := Int.lt_floor_add_one (Δ n + 1 / 2)
            rw [hk] at this
            exact_mod_cast this
          constructor <;> dsimp [Δ] at hge hlt ⊢ <;> linarith
        · exact hΔ_mono n (n + 1) (by omega) (by omega) (by omega)
      -- Bound S_mid trivially by cardinality ≤ 1 + 2 δ / lam
      have hmid_bd : ‖∑ n ∈ S_mid, e1 (f n)‖ ≤ 1 + 2 * δ / lam := by
        have htri : ‖∑ n ∈ S_mid, e1 (f n)‖ ≤ (S_mid.card : ℝ) := by
          refine (norm_sum_le _ _).trans_eq ?_
          simp [norm_e1]
        refine htri.trans ?_
        by_cases hne : S_mid.Nonempty
        · set n0 := S_mid.min' hne
          set n1 := S_mid.max' hne
          have hn0 := Finset.mem_filter.mp (S_mid.min'_mem hne)
          have hn1 := Finset.mem_filter.mp (S_mid.max'_mem hne)
          have hn0I := Finset.mem_Ico.mp hn0.1
          have hn1I := Finset.mem_Ico.mp hn1.1
          have hle : n0 ≤ n1 := S_mid.min'_le n1 (S_mid.max'_mem hne)
          have hsub : S_mid ⊆ Finset.Icc n0 n1 := fun n hn =>
            Finset.mem_Icc.mpr ⟨S_mid.min'_le n hn, S_mid.le_max' n hn⟩
          have hcard : S_mid.card ≤ n1 - n0 + 1 := by
            calc S_mid.card ≤ (Finset.Icc n0 n1).card := Finset.card_le_card hsub
              _ = n1 + 1 - n0 := Nat.card_Icc n0 n1
              _ = n1 - n0 + 1 := by omega
          have hdiff := diff_ge_mul_of_step (g := Δ) hstep n0 n1 hn0I.1 hle hn1I.2
          have hgap : Δ n1 - Δ n0 < 2 * δ := by linarith [hn0.2.2.1, hn1.2.2.2]
          have hmul : ((n1 - n0 : ℕ) : ℝ) * lam ≤ 2 * δ := by linarith
          have hdiv : ((n1 - n0 : ℕ) : ℝ) ≤ 2 * δ / lam := (le_div_iff₀ hlam).mpr hmul
          have hcardR : (S_mid.card : ℝ) ≤ ((n1 - n0 : ℕ) : ℝ) + 1 := by exact_mod_cast hcard
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          rw [hne, Finset.card_empty, Nat.cast_zero]
          positivity
      -- Combine the 3 bounds and evaluate min
      have hcomb : ‖∑ n ∈ Sk, e1 (f n)‖ ≤ 3 + 2 / δ + 2 * δ / lam := by
        rw [hSk_eq]
        have h1 := norm_add_le ((∑ n ∈ S_lo, e1 (f n)) + ∑ n ∈ S_mid, e1 (f n))
          (∑ n ∈ S_hi, e1 (f n))
        have h2 := norm_add_le (∑ n ∈ S_lo, e1 (f n)) (∑ n ∈ S_mid, e1 (f n))
        have h2d : 1 / δ + 1 / δ = 2 / δ := by ring
        linarith
      refine hcomb.trans ?_
      by_cases hcase : Real.sqrt lam / 2 ≤ 1 / 4
      · have hδeq : δ = Real.sqrt lam / 2 := min_eq_right hcase
        rw [hδeq]
        have h1 : 2 / (Real.sqrt lam / 2) = 4 / Real.sqrt lam := by ring
        have h2 : 2 * (Real.sqrt lam / 2) / lam = 1 / Real.sqrt lam := by
          have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam.le
          field_simp [hsqrt_pos.ne']
          linarith
        have h5 : 4 / Real.sqrt lam + 1 / Real.sqrt lam = 5 / Real.sqrt lam := by ring
        rw [h1, h2]
        linarith
      · push Not at hcase
        have hδeq : δ = 1 / 4 := min_eq_left hcase.le
        rw [hδeq]
        have hlam_gt : (1 / 4 : ℝ) < lam := by
          have : (1 / 2 : ℝ) < Real.sqrt lam := by linarith
          nlinarith [Real.mul_self_sqrt hlam.le]
        have h2 : 2 * (1 / 4 : ℝ) / lam ≤ 2 := by
          rw [div_le_iff₀ hlam]; linarith
        have hpos : 0 ≤ 5 / Real.sqrt lam := by positivity
        linarith
    -- Sum fiber bounds over k ∈ Icc kmin kmax
    have hcard_le : ((Finset.Icc kmin kmax).card : ℝ) ≤ L + 2 := by
      rw [Int.card_Icc]
      have hnn : 0 ≤ kmax + 1 - kmin := by omega
      have hcast : ((Int.toNat (kmax + 1 - kmin) : ℕ) : ℝ) = ((kmax + 1 - kmin : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hnn
      rw [hcast]
      push_cast
      have h1 : (kmax : ℝ) ≤ Δ (b - 1) + 1 / 2 := Int.floor_le _
      have h2 : Δ M + 1 / 2 - 1 < (kmin : ℝ) := by
        have := Int.lt_floor_add_one (Δ M + 1 / 2); linarith
      have h3 : Δ (b - 1) - Δ M ≤ L := by
        have hbm : b - 1 + 1 = b := by omega
        dsimp [Δ]; rw [hbm]; exact hspan hMb
      linarith
    rw [hpart]
    calc ‖∑ k ∈ Finset.Icc kmin kmax,
            ∑ n ∈ (Finset.Ico M b).filter (fun n => ⌊Δ n + 1 / 2⌋ = k), e1 (f n)‖
        ≤ ∑ k ∈ Finset.Icc kmin kmax,
            ‖∑ n ∈ (Finset.Ico M b).filter (fun n => ⌊Δ n + 1 / 2⌋ = k), e1 (f n)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _k ∈ Finset.Icc kmin kmax, (13 + 5 / Real.sqrt lam) :=
          Finset.sum_le_sum hfiber
      _ = ((Finset.Icc kmin kmax).card : ℝ) * (13 + 5 / Real.sqrt lam) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (L + 2) * (13 + 5 / Real.sqrt lam) := by
          have hpos : 0 ≤ 13 + 5 / Real.sqrt lam := by positivity
          exact mul_le_mul_of_nonneg_right hcard_le hpos
  · have hemp : Finset.Ico M b = ∅ := Finset.Ico_eq_empty hMb
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity

lemma van_der_corput_k2_dec (f : ℕ → ℝ) (M b : ℕ) (lam L : ℝ)
    (hlam : 0 < lam) (hL : 0 ≤ L)
    (hstep : ∀ n, M ≤ n → n + 1 < b → lam ≤ (f (n + 1) - f n) - (f (n + 2) - f (n + 1)))
    (hspan : M < b → (f (M + 1) - f M) - (f b - f (b - 1)) ≤ L) :
    ‖∑ n ∈ Finset.Ico M b, e1 (f n)‖ ≤ (L + 2) * (13 + 5 / Real.sqrt lam) := by
  have hconj : ‖∑ n ∈ Finset.Ico M b, e1 (f n)‖ = ‖∑ n ∈ Finset.Ico M b, e1 (-f n)‖ := by
    rw [← Complex.norm_conj, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    exact (e1_neg (f n)).symm
  rw [hconj]
  refine van_der_corput_k2_inc (fun n => -f n) M b lam L hlam hL ?_ ?_
  · intro n hn1 hn2
    have := hstep n hn1 hn2
    linarith
  · intro hMb
    have := hspan hMb
    linarith

/- ### 3. Weyl-van der Corput A-Process -/

theorem weyl_A_process (f : ℕ → ℝ) (M b H : ℕ) (hMb : M ≤ b) (hH : 1 ≤ H) :
    ‖∑ n ∈ Finset.Ico M b, e1 (f n)‖ ^ 2 ≤
      (((b - M + H : ℕ) : ℝ) / (H : ℝ)) *
        (((b - M : ℕ) : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H,
          ‖∑ n ∈ Finset.Ico M (b - h), e1 (f (n + h) - f n)‖) := by
  set a : ℤ → ℂ := fun n => if (M : ℤ) ≤ n ∧ n < (b : ℤ) then e1 (f n.toNat) else 0
  set Rset : Finset ℤ := Finset.Ico (M : ℤ) ((b + H : ℕ) : ℤ)
  set S : ℂ := ∑ n ∈ Finset.Ico M b, e1 (f n)
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  -- Step 1: H * S = ∑ r ∈ Rset, ∑ h ∈ range H, a (r - h)
  have hHS : (H : ℂ) * S = ∑ r ∈ Rset, ∑ h ∈ Finset.range H, a (r - (h : ℤ)) := by
    rw [Finset.sum_comm]
    have hinner : ∀ h ∈ Finset.range H, ∑ r ∈ Rset, a (r - (h : ℤ)) = S := by
      intro h hh
      rw [Finset.mem_range] at hh
      have hsub : Finset.Ico ((M + h : ℕ) : ℤ) ((b + h : ℕ) : ℤ) ⊆ Rset := by
        intro r hr
        simp only [Finset.mem_Ico, Rset] at hr ⊢
        omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_nbij (fun r => (r - (h : ℤ)).toNat) ?_ ?_ ?_ ?_
        · intro r hr
          simp only [Finset.mem_Ico] at hr ⊢
          omega
        · intro r1 hr1 r2 hr2 heq
          simp only [Finset.mem_coe, Finset.mem_Ico] at hr1 hr2
          dsimp only at heq
          omega
        · intro n hn
          simp only [Finset.mem_coe, Finset.mem_Ico] at hn
          refine ⟨(n + h : ℤ), by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, ?_⟩
          dsimp only
          omega
        · intro r hr
          simp only [Finset.mem_Ico] at hr
          dsimp [a]
          rw [if_pos (by omega)]
      · intro r hr hnot
        simp only [Finset.mem_Ico, Rset] at hr hnot
        dsimp [a]
        rw [if_neg (by omega)]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  -- Step 2: Cauchy-Schwarz on Rset
  have hRcard : Rset.card = b - M + H := by
    dsimp [Rset]
    rw [Int.card_Ico]
    omega
  have hCS : ‖(H : ℂ) * S‖ ^ 2 ≤
      ((b - M + H : ℕ) : ℝ) * ∑ r ∈ Rset, ‖∑ h ∈ Finset.range H, a (r - (h : ℤ))‖ ^ 2 := by
    rw [hHS]
    have htri : ‖∑ r ∈ Rset, ∑ h ∈ Finset.range H, a (r - (h : ℤ))‖ ≤
        ∑ r ∈ Rset, ‖∑ h ∈ Finset.range H, a (r - (h : ℤ))‖ := norm_sum_le _ _
    have hsq := sq_le_sq' (by linarith [norm_nonneg (∑ r ∈ Rset, ∑ h ∈ Finset.range H, a (r - (h : ℤ)))]) htri
    have hcs := sq_sum_le_card_mul_sum_sq (s := Rset)
      (f := fun r => ‖∑ h ∈ Finset.range H, a (r - (h : ℤ))‖)
    rw [hRcard] at hcs
    exact hsq.trans hcs
  -- Step 3: Expand ∑_r ‖∑_h a(r - h)‖^2 into diagonal + off-diagonal shifted sums
  have hexpand : ∑ r ∈ Rset, ‖∑ h ∈ Finset.range H, a (r - (h : ℤ))‖ ^ 2 ≤
      (H : ℝ) * ((b - M : ℕ) : ℝ) +
        2 * (H : ℝ) * ∑ h ∈ Finset.Ico 1 H,
          ‖∑ n ∈ Finset.Ico M (b - h), e1 (f (n + h) - f n)‖ := by
    have hre_eq : ∀ r : ℤ, ‖∑ h ∈ Finset.range H, a (r - (h : ℤ))‖ ^ 2 =
        (∑ h1 ∈ Finset.range H, ∑ h2 ∈ Finset.range H,
          a (r - (h1 : ℤ)) * starRingEnd ℂ (a (r - (h2 : ℤ)))).re := by
      intro r
      have hns : ((‖∑ h ∈ Finset.range H, a (r - (h : ℤ))‖ ^ 2 : ℝ) : ℂ) =
          (∑ h ∈ Finset.range H, a (r - (h : ℤ))) *
            starRingEnd ℂ (∑ h ∈ Finset.range H, a (r - (h : ℤ))) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hre := congrArg Complex.re hns
      rw [Complex.ofReal_re] at hre
      rw [hre, map_sum, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun h1 _ => ?_
      rw [Finset.mul_sum]
    simp_rw [hre_eq]
    rw [← Complex.re_sum, Finset.sum_comm]
    have hswap : (∑ h1 ∈ Finset.range H, ∑ r ∈ Rset, ∑ h2 ∈ Finset.range H,
        a (r - (h1 : ℤ)) * starRingEnd ℂ (a (r - (h2 : ℤ)))).re =
        ∑ h1 ∈ Finset.range H, ∑ h2 ∈ Finset.range H,
          (∑ r ∈ Rset, a (r - (h1 : ℤ)) * starRingEnd ℂ (a (r - (h2 : ℤ)))).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun h1 _ => ?_
      rw [Finset.sum_comm, Complex.re_sum]
    rw [hswap]
    -- Bound each inner pair (h1, h2)
    have hpair_eq : ∀ h1 ∈ Finset.range H, ∀ h2 ∈ Finset.range H,
        (∑ r ∈ Rset, a (r - (h1 : ℤ)) * starRingEnd ℂ (a (r - (h2 : ℤ)))).re ≤
          if h1 = h2 then ((b - M : ℕ) : ℝ)
          else if h1 < h2 then ‖∑ n ∈ Finset.Ico M (b - (h2 - h1)), e1 (f (n + (h2 - h1)) - f n)‖
          else ‖∑ n ∈ Finset.Ico M (b - (h1 - h2)), e1 (f (n + (h1 - h2)) - f n)‖ := by
      intro h1 hh1 h2 hh2
      rw [Finset.mem_range] at hh1 hh2
      -- Helper for any u ≤ v < H
      have hshift_eq : ∀ u v : ℕ, u < H → v < H → u ≤ v →
          ∑ r ∈ Rset, a (r - (u : ℤ)) * starRingEnd ℂ (a (r - (v : ℤ))) =
            ∑ n ∈ Finset.Ico M (b - (v - u)), e1 (f (n + (v - u)) - f n) := by
        intro u v hu hv huv
        have hsub : Finset.Ico ((M + v : ℕ) : ℤ) ((b + u : ℕ) : ℤ) ⊆ Rset := by
          intro r hr; simp only [Finset.mem_Ico, Rset] at hr ⊢; omega
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_nbij (fun r => (r - (v : ℤ)).toNat) ?_ ?_ ?_ ?_
          · intro r hr; simp only [Finset.mem_Ico] at hr ⊢; omega
          · intro r1 hr1 r2 hr2 heq
            simp only [Finset.mem_coe, Finset.mem_Ico] at hr1 hr2
            dsimp only at heq
            omega
          · intro n hn
            simp only [Finset.mem_coe, Finset.mem_Ico] at hn
            refine ⟨(n + v : ℤ), by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
          · intro r hr
            simp only [Finset.mem_Ico] at hr
            dsimp only [a]
            rw [if_pos (by omega), if_pos (by omega), ← e1_neg, ← e1_add]
            have hidx : (r - (u : ℤ)).toNat = (r - (v : ℤ)).toNat + (v - u) := by omega
            rw [hidx, ← sub_eq_add_neg]
        · intro r hr hnot
          simp only [Finset.mem_Ico, Rset] at hr hnot
          dsimp [a]
          by_cases h1 : (M : ℤ) ≤ r - (u : ℤ) ∧ r - (u : ℤ) < (b : ℤ)
          · rw [if_pos h1, if_neg (by omega), map_zero, mul_zero]
          · rw [if_neg h1, zero_mul]
      split_ifs with heq hlt
      · subst heq
        rw [hshift_eq h1 h1 hh1 hh1 le_rfl]
        simp only [Nat.sub_self, Nat.sub_zero, add_zero, sub_self]
        have he10 : e1 0 = 1 := by unfold e1; simp
        simp only [he10, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one, Complex.natCast_re]
        exact le_rfl
      · rw [hshift_eq h1 h2 hh1 hh2 hlt.le]
        exact Complex.re_le_norm _
      · have hgt : h2 ≤ h1 := Nat.le_of_not_lt hlt
        have hconj : ∑ r ∈ Rset, a (r - (h1 : ℤ)) * starRingEnd ℂ (a (r - (h2 : ℤ))) =
            starRingEnd ℂ (∑ r ∈ Rset, a (r - (h2 : ℤ)) * starRingEnd ℂ (a (r - (h1 : ℤ)))) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp [map_mul, mul_comm]
        rw [hconj, Complex.conj_re, hshift_eq h2 h1 hh2 hh1 hgt]
        exact Complex.re_le_norm _
    have hsum_le : ∑ h1 ∈ Finset.range H, ∑ h2 ∈ Finset.range H,
        (∑ r ∈ Rset, a (r - (h1 : ℤ)) * starRingEnd ℂ (a (r - (h2 : ℤ)))).re ≤
        ∑ h1 ∈ Finset.range H, ∑ h2 ∈ Finset.range H,
          (if h1 = h2 then ((b - M : ℕ) : ℝ)
          else if h1 < h2 then ‖∑ n ∈ Finset.Ico M (b - (h2 - h1)), e1 (f (n + (h2 - h1)) - f n)‖
          else ‖∑ n ∈ Finset.Ico M (b - (h1 - h2)), e1 (f (n + (h1 - h2)) - f n)‖) :=
      Finset.sum_le_sum fun h1 hh1 => Finset.sum_le_sum fun h2 hh2 => hpair_eq h1 hh1 h2 hh2
    refine hsum_le.trans ?_
    set B : ℕ → ℝ := fun h => ‖∑ n ∈ Finset.Ico M (b - h), e1 (f (n + h) - f n)‖
    -- Split each row into h2 = h1, h2 > h1, h2 < h1
    have hrow : ∀ h1 ∈ Finset.range H,
        ∑ h2 ∈ Finset.range H,
          (if h1 = h2 then ((b - M : ℕ) : ℝ)
          else if h1 < h2 then B (h2 - h1)
          else B (h1 - h2)) ≤
          ((b - M : ℕ) : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H, B h := by
      intro h1 hh1
      rw [Finset.mem_range] at hh1
      have hsplit : ∑ h2 ∈ Finset.range H,
          (if h1 = h2 then ((b - M : ℕ) : ℝ)
          else if h1 < h2 then B (h2 - h1)
          else B (h1 - h2)) =
          ((b - M : ℕ) : ℝ) +
            (∑ h2 ∈ (Finset.range H).filter (fun h2 => h1 < h2), B (h2 - h1)) +
            (∑ h2 ∈ (Finset.range H).filter (fun h2 => h2 < h1), B (h1 - h2)) := by
        have hpart : Finset.range H = ({h1} ∪ (Finset.range H).filter (fun h2 => h1 < h2)) ∪
            (Finset.range H).filter (fun h2 => h2 < h1) := by
          ext x; simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter,
            Finset.mem_range]; omega
        have hd1 : Disjoint ({h1} : Finset ℕ) ((Finset.range H).filter (fun h2 => h1 < h2)) := by
          rw [Finset.disjoint_singleton_left]; simp
        have hd2 : Disjoint ({h1} ∪ (Finset.range H).filter (fun h2 => h1 < h2))
            ((Finset.range H).filter (fun h2 => h2 < h1)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter] at hx1 hx2
          rcases hx1 with rfl | hx1 <;> omega
        conv_lhs => rw [hpart]
        rw [Finset.sum_union hd2, Finset.sum_union hd1, Finset.sum_singleton, if_pos rfl]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun h2 hh2 => ?_
          have hlt2 : h1 < h2 := (Finset.mem_filter.mp hh2).2
          rw [if_neg (show h1 ≠ h2 by omega), if_pos hlt2]
        · refine Finset.sum_congr rfl fun h2 hh2 => ?_
          have hlt2 : h2 < h1 := (Finset.mem_filter.mp hh2).2
          rw [if_neg (show h1 ≠ h2 by omega), if_neg (show ¬ h1 < h2 by omega)]
      rw [hsplit]
      have hgt_le : ∑ h2 ∈ (Finset.range H).filter (fun h2 => h1 < h2), B (h2 - h1) ≤
          ∑ h ∈ Finset.Ico 1 H, B h := by
        have heq : ∑ h2 ∈ (Finset.range H).filter (fun h2 => h1 < h2), B (h2 - h1) =
            ∑ h ∈ Finset.Ico 1 (H - h1), B h := by
          refine Finset.sum_nbij (fun h2 => h2 - h1) ?_ ?_ ?_ ?_
          · intro h2 hh2; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hh2 ⊢; omega
          · intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
            dsimp only at hab; omega
          · intro h hh
            simp only [Finset.mem_coe, Finset.mem_Ico] at hh
            exact ⟨h + h1, by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]; omega,
              by dsimp only; omega⟩
          · intro _ _; rfl
        rw [heq]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) (fun h _ _ => norm_nonneg _)
        simp only [Finset.mem_Ico] at hh ⊢; omega
      have hlt_le : ∑ h2 ∈ (Finset.range H).filter (fun h2 => h2 < h1), B (h1 - h2) ≤
          ∑ h ∈ Finset.Ico 1 H, B h := by
        have heq : ∑ h2 ∈ (Finset.range H).filter (fun h2 => h2 < h1), B (h1 - h2) =
            ∑ h ∈ Finset.Ico 1 (h1 + 1), B h := by
          refine Finset.sum_nbij (fun h2 => h1 - h2) ?_ ?_ ?_ ?_
          · intro h2 hh2; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hh2 ⊢; omega
          · intro a ha b hb hab
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at ha hb
            dsimp only at hab; omega
          · intro h hh
            simp only [Finset.mem_coe, Finset.mem_Ico] at hh
            exact ⟨h1 - h, by simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]; omega,
              by dsimp only; omega⟩
          · intro _ _; rfl
        rw [heq]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) (fun h _ _ => norm_nonneg _)
        simp only [Finset.mem_Ico] at hh ⊢; omega
      linarith
    calc _ ≤ ∑ _h1 ∈ Finset.range H, (((b - M : ℕ) : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H, B h) :=
          Finset.sum_le_sum hrow
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  -- Step 4: Divide by H^2
  have hnorm : ‖(H : ℂ) * S‖ ^ 2 = (H : ℝ) ^ 2 * ‖S‖ ^ 2 := by
    rw [norm_mul, Complex.norm_natCast, mul_pow]
  rw [hnorm] at hCS
  have hbound : (H : ℝ) ^ 2 * ‖S‖ ^ 2 ≤
      ((b - M + H : ℕ) : ℝ) * ((H : ℝ) * (((b - M : ℕ) : ℝ) +
        2 * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico M (b - h), e1 (f (n + h) - f n)‖)) := by
    calc (H : ℝ) ^ 2 * ‖S‖ ^ 2
        ≤ ((b - M + H : ℕ) : ℝ) * ∑ r ∈ Rset, ‖∑ h ∈ Finset.range H, a (r - (h : ℤ))‖ ^ 2 := hCS
      _ ≤ ((b - M + H : ℕ) : ℝ) * ((H : ℝ) * ((b - M : ℕ) : ℝ) +
            2 * (H : ℝ) * ∑ h ∈ Finset.Ico 1 H,
              ‖∑ n ∈ Finset.Ico M (b - h), e1 (f (n + h) - f n)‖) :=
          mul_le_mul_of_nonneg_left hexpand (Nat.cast_nonneg _)
      _ = _ := by ring
  have hH2 : (0 : ℝ) < (H : ℝ) ^ 2 := by positivity
  rw [show (((b - M + H : ℕ) : ℝ) / (H : ℝ)) *
      (((b - M : ℕ) : ℝ) + 2 * ∑ h ∈ Finset.Ico 1 H,
        ‖∑ n ∈ Finset.Ico M (b - h), e1 (f (n + h) - f n)‖) =
      (((b - M + H : ℕ) : ℝ) * ((H : ℝ) * (((b - M : ℕ) : ℝ) +
        2 * ∑ h ∈ Finset.Ico 1 H,
          ‖∑ n ∈ Finset.Ico M (b - h), e1 (f (n + h) - f n)‖))) / (H : ℝ) ^ 2 by
    field_simp [hH_pos.ne']]
  exact (le_div_iff₀ hH2).mpr (by linarith)

/- ### 4. Elementary Logarithm Difference & Inverse-Square-Root Sum Bounds -/

lemma log_one_add_le {u : ℝ} (hu : 0 ≤ u) : Real.log (1 + u) ≤ u := by
  have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < 1 + u)
  linarith

lemma log_one_add_ge {u : ℝ} (hu : 0 ≤ u) : u / (1 + u) ≤ Real.log (1 + u) := by
  have h1 : (0 : ℝ) < 1 + u := by linarith
  have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1)
  rw [Real.log_inv] at h2
  have h3 : 1 - (1 + u)⁻¹ = u / (1 + u) := by field_simp [h1.ne']; ring
  linarith

lemma log_succ_sub_log (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) = Real.log (1 + 1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [← Real.log_div (by positivity) hn_pos.ne']
  congr 1
  push_cast
  field_simp [hn_pos.ne']

lemma log_step_bounds (n : ℕ) (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1) ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ∧
    Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [log_succ_sub_log n hn]
  constructor
  · have h := log_one_add_ge (show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity)
    have heq : (1 / (n : ℝ)) / (1 + 1 / (n : ℝ)) = 1 / ((n : ℝ) + 1) := by
      field_simp [hn_pos.ne']
    rwa [heq] at h
  · exact log_one_add_le (by positivity)

lemma log_diff2_eq (n : ℕ) (hn : 1 ≤ n) :
    (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) -
      (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) =
      Real.log (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [log_succ_sub_log n hn, log_succ_sub_log (n + 1) (by omega),
    ← Real.log_div (by positivity) (by positivity)]
  congr 1
  push_cast
  field_simp [hn_pos.ne']
  ring

lemma log_diff2_ge (n : ℕ) (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1) ^ 2 ≤
      (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) -
        (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [log_diff2_eq n hn]
  have h := log_one_add_ge (show (0 : ℝ) ≤ 1 / ((n : ℝ) * ((n : ℝ) + 2)) by positivity)
  have heq : (1 / ((n : ℝ) * ((n : ℝ) + 2))) / (1 + 1 / ((n : ℝ) * ((n : ℝ) + 2))) =
      1 / ((n : ℝ) + 1) ^ 2 := by
    field_simp [hn_pos.ne']
    ring
  rwa [heq] at h

lemma log_shift_diff_bounds (n h : ℕ) (hn : 1 ≤ n) (hh : 1 ≤ h) :
    0 < (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) -
        (Real.log ((n + h + 1 : ℕ) : ℝ) - Real.log ((n + h : ℕ) : ℝ)) ∧
    (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) -
        (Real.log ((n + h + 1 : ℕ) : ℝ) - Real.log ((n + h : ℕ) : ℝ)) ≤
      (h : ℝ) / (n : ℝ) ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  have heq : (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) -
      (Real.log ((n + h + 1 : ℕ) : ℝ) - Real.log ((n + h : ℕ) : ℝ)) =
      Real.log (1 + (h : ℝ) / ((n : ℝ) * ((n : ℝ) + (h : ℝ) + 1))) := by
    rw [log_succ_sub_log n hn, log_succ_sub_log (n + h) (by omega),
      ← Real.log_div (by positivity) (by positivity)]
    congr 1
    push_cast
    field_simp [hn_pos.ne']
    ring
  rw [heq]
  constructor
  · have hpos : 0 < (h : ℝ) / ((n : ℝ) * ((n : ℝ) + (h : ℝ) + 1)) := by positivity
    exact Real.log_pos (by linarith)
  · refine (log_one_add_le (by positivity)).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hn_pos hh_pos]

lemma log_diff3_ge (M n h : ℕ) (hM : 1 ≤ M) (hn1 : M ≤ n) (hn2 : n < 2 * M)
    (hh1 : 1 ≤ h) (hh2 : h < M) :
    (h : ℝ) / (120 * (M : ℝ) ^ 3) ≤
      ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) -
        (Real.log ((n + h + 1 : ℕ) : ℝ) - Real.log ((n + h : ℕ) : ℝ))) -
      ((Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) -
        (Real.log ((n + h + 2 : ℕ) : ℝ) - Real.log ((n + h + 1 : ℕ) : ℝ))) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
  have hrearr :
      ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) -
        (Real.log ((n + h + 1 : ℕ) : ℝ) - Real.log ((n + h : ℕ) : ℝ))) -
      ((Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) -
        (Real.log ((n + h + 2 : ℕ) : ℝ) - Real.log ((n + h + 1 : ℕ) : ℝ))) =
      ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) -
        (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))) -
      ((Real.log ((n + h + 1 : ℕ) : ℝ) - Real.log ((n + h : ℕ) : ℝ)) -
        (Real.log ((n + h + 2 : ℕ) : ℝ) - Real.log ((n + h + 1 : ℕ) : ℝ))) := by ring
  rw [hrearr, log_diff2_eq n (by omega), log_diff2_eq (n + h) (by omega)]
  set A : ℝ := 1 / ((n : ℝ) * ((n : ℝ) + 2))
  set B : ℝ := 1 / (((n + h : ℕ) : ℝ) * (((n + h : ℕ) : ℝ) + 2))
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_pos : 0 < B := by dsimp [B]; positivity
  have hBA : B < A := by
    dsimp [A, B]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith
  have hlog_eq : Real.log (1 + A) - Real.log (1 + B) = Real.log (1 + (A - B) / (1 + B)) := by
    rw [← Real.log_div (by linarith) (by linarith)]
    congr 1
    field_simp [(by linarith : (1 : ℝ) + B ≠ 0)]
    ring
  rw [hlog_eq]
  have hge := log_one_add_ge (show 0 ≤ (A - B) / (1 + B) by positivity)
  have hsimp : ((A - B) / (1 + B)) / (1 + (A - B) / (1 + B)) = (A - B) / (1 + A) := by
    field_simp [(by linarith : (1 : ℝ) + B ≠ 0), (by linarith : (1 : ℝ) + A ≠ 0)]
    ring
  rw [hsimp] at hge
  refine le_trans ?_ hge
  have hA_le : 1 + A ≤ 2 := by
    dsimp [A]
    have : (1 : ℝ) ≤ (n : ℝ) * ((n : ℝ) + 2) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      nlinarith
    have : 1 / ((n : ℝ) * ((n : ℝ) + 2)) ≤ 1 := (div_le_one (by positivity)).mpr this
    linarith
  have hAB : A - B = (h : ℝ) * (2 * (n : ℝ) + (h : ℝ) + 2) /
      ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + (h : ℝ)) * ((n : ℝ) + (h : ℝ) + 2)) := by
    dsimp [A, B]
    push_cast
    field_simp [hn_pos.ne']
    ring
  have hMn : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hn2M : (n : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hn2.le
  have hhM : (h : ℝ) ≤ (M : ℝ) := by exact_mod_cast hh2.le
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hnum : 2 * (h : ℝ) * (M : ℝ) ≤ (h : ℝ) * (2 * (n : ℝ) + (h : ℝ) + 2) := by nlinarith
  have hden : (n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + (h : ℝ)) * ((n : ℝ) + (h : ℝ) + 2) ≤
      120 * (M : ℝ) ^ 4 := by
    have c1 : (n : ℝ) ≤ 2 * (M : ℝ) := hn2M
    have c2 : (n : ℝ) + 2 ≤ 4 * (M : ℝ) := by linarith
    have c3 : (n : ℝ) + (h : ℝ) ≤ 3 * (M : ℝ) := by linarith
    have c4 : (n : ℝ) + (h : ℝ) + 2 ≤ 5 * (M : ℝ) := by linarith
    have p12 : (n : ℝ) * ((n : ℝ) + 2) ≤ (2 * (M : ℝ)) * (4 * (M : ℝ)) :=
      mul_le_mul c1 c2 (by positivity) (by positivity)
    have p34 : ((n : ℝ) + (h : ℝ)) * ((n : ℝ) + (h : ℝ) + 2) ≤ (3 * (M : ℝ)) * (5 * (M : ℝ)) :=
      mul_le_mul c3 c4 (by positivity) (by positivity)
    have p1234 := mul_le_mul p12 p34 (by positivity) (by positivity)
    linarith
  have hAB_ge : (h : ℝ) / (60 * (M : ℝ) ^ 3) ≤ A - B := by
    rw [hAB, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (h : ℝ) * ((n : ℝ) * ((n : ℝ) + 2) * ((n : ℝ) + (h : ℝ)) * ((n : ℝ) + (h : ℝ) + 2))
        ≤ (h : ℝ) * (120 * (M : ℝ) ^ 4) := mul_le_mul_of_nonneg_left hden hh_pos.le
      _ = (2 * (h : ℝ) * (M : ℝ)) * (60 * (M : ℝ) ^ 3) := by ring
      _ ≤ ((h : ℝ) * (2 * (n : ℝ) + (h : ℝ) + 2)) * (60 * (M : ℝ) ^ 3) :=
          mul_le_mul_of_nonneg_right hnum (by positivity)
  calc (h : ℝ) / (120 * (M : ℝ) ^ 3)
      = ((h : ℝ) / (60 * (M : ℝ) ^ 3)) / 2 := by ring
    _ ≤ (A - B) / (1 + A) :=
        div_le_div₀ (by linarith) hAB_ge (by positivity) hA_le

lemma sum_inv_sqrt_le (H : ℕ) :
    ∑ h ∈ Finset.Ico 1 H, (1 / Real.sqrt (h : ℝ)) ≤ 2 * Real.sqrt (H : ℝ) := by
  have hterm : ∀ h : ℕ, 1 ≤ h →
      1 / Real.sqrt (h : ℝ) ≤ 2 * (Real.sqrt (h : ℝ) - Real.sqrt ((h - 1 : ℕ) : ℝ)) := by
    intro h hh
    have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
    have hsq_pos : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr hh_pos
    have hhm : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
      have : h = (h - 1) + 1 := by omega
      have hcast : (h : ℝ) = ((h - 1 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    have hle : Real.sqrt ((h - 1 : ℕ) : ℝ) ≤ Real.sqrt (h : ℝ) :=
      Real.sqrt_le_sqrt (by rw [hhm]; linarith)
    have hprod : (Real.sqrt (h : ℝ) - Real.sqrt ((h - 1 : ℕ) : ℝ)) *
        (Real.sqrt (h : ℝ) + Real.sqrt ((h - 1 : ℕ) : ℝ)) = 1 := by
      have h1 := Real.mul_self_sqrt hh_pos.le
      have h2 : Real.sqrt ((h - 1 : ℕ) : ℝ) * Real.sqrt ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _), hhm]
      nlinarith
    have hsum_le : Real.sqrt (h : ℝ) + Real.sqrt ((h - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (h : ℝ) := by
      linarith
    have hsum_pos : 0 < Real.sqrt (h : ℝ) + Real.sqrt ((h - 1 : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ hsq_pos]
    have hdiff_nn : 0 ≤ Real.sqrt (h : ℝ) - Real.sqrt ((h - 1 : ℕ) : ℝ) := by linarith
    nlinarith
  by_cases hH : 1 ≤ H
  · calc ∑ h ∈ Finset.Ico 1 H, (1 / Real.sqrt (h : ℝ))
        ≤ ∑ h ∈ Finset.Ico 1 H, (2 * (Real.sqrt (h : ℝ) - Real.sqrt ((h - 1 : ℕ) : ℝ))) :=
          Finset.sum_le_sum fun h hh => hterm h (Finset.mem_Ico.mp hh).1
      _ = 2 * ∑ h ∈ Finset.Ico 1 H, (Real.sqrt (h : ℝ) - Real.sqrt ((h - 1 : ℕ) : ℝ)) := by
          rw [Finset.mul_sum]
      _ = 2 * Real.sqrt ((H - 1 : ℕ) : ℝ) := by
          congr 1
          induction H, hH using Nat.le_induction with
          | base => simp
          | succ k hk ih =>
            have hsplit : Finset.Ico 1 (k + 1) = insert k (Finset.Ico 1 k) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hsplit, Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]
            ring
      _ ≤ 2 * Real.sqrt (H : ℝ) := by
          gcongr; exact_mod_cast Nat.sub_le H 1
  · have hemp : Finset.Ico 1 H = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

/- ### 5. Four-Regime Weyl Bound on Dyadic Exponential Sums -/

lemma dyadic_exp_sum_reg0 {t : ℝ} (ht : 1000 ≤ t) {M b : ℕ}
    (hM1 : 1 ≤ M) (hMb : M ≤ b) (hb : b ≤ 2 * M) (hreg0 : (M : ℝ) ≤ 4 * t ^ (1 / 3 : ℝ)) :
    ‖∑ n ∈ Finset.Ico M b, e1 (-(t / (2 * Real.pi)) * Real.log n)‖ ≤
      160 * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by
  have ht_pos : 0 < t := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have ht13_pos : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht_pos _
  have ht16_pos : 0 < t ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos ht_pos _
  have hM12_pos : 0 < (M : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hM_pos _
  have htri : ‖∑ n ∈ Finset.Ico M b, e1 (-(t / (2 * Real.pi)) * Real.log n)‖ ≤ ((b - M : ℕ) : ℝ) := by
    refine (norm_sum_le _ _).trans_eq ?_
    simp [norm_e1, Nat.card_Ico]
  have hcard : ((b - M : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : b - M ≤ M)
  have hM12_le : (M : ℝ) ^ (1 / 2 : ℝ) ≤ 2 * t ^ (1 / 6 : ℝ) := by
    have h1 : (M : ℝ) ^ (1 / 2 : ℝ) ≤ (4 * t ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow hM_pos.le hreg0 (by norm_num)
    have h2 : (4 * t ^ (1 / 3 : ℝ)) ^ (1 / 2 : ℝ) = 2 * t ^ (1 / 6 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) ht13_pos.le, ← Real.rpow_mul ht_pos.le]
      have h4 : (4 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h4]; norm_num
    linarith
  have hM_eq : (M : ℝ) = (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hM_pos]; norm_num
  have hprod : (M : ℝ) ≤ 2 * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by
    calc (M : ℝ) = (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := hM_eq
      _ ≤ (M : ℝ) ^ (1 / 2 : ℝ) * (2 * t ^ (1 / 6 : ℝ)) :=
          mul_le_mul_of_nonneg_left hM12_le hM12_pos.le
      _ = 2 * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by ring
  linarith [mul_nonneg hM12_pos.le ht16_pos.le]

lemma dyadic_exp_sum_reg1 {t : ℝ} (ht : 1000 ≤ t) {M b : ℕ}
    (hM1 : 1 ≤ M) (hM_hi : (M : ℝ) ≤ t ^ (5 / 3 : ℝ)) (hb : b ≤ 2 * M)
    (hreg1 : t ≤ (M : ℝ)) :
    ‖∑ n ∈ Finset.Ico M b, e1 (-(t / (2 * Real.pi)) * Real.log n)‖ ≤
      160 * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by
  set f : ℕ → ℝ := fun n => -(t / (2 * Real.pi)) * Real.log n
  have ht_pos : 0 < t := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hpi_lo : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hpi_hi : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
  have hM12_pos : 0 < (M : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hM_pos _
  set δ : ℝ := t / (21 * (M : ℝ))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hkl : ‖∑ n ∈ Finset.Ico M b, e1 (f n)‖ ≤ 1 + 1 / δ := by
    refine kusmin_landau f M b (-1) δ hδ_pos ?_ (Or.inl ?_)
    · intro n hn
      simp only [Finset.mem_Ico] at hn
      have hn1 : 1 ≤ n := by omega
      have hst := log_step_bounds n hn1
      have hdiff : f (n + 1) - f n = -(t / (2 * Real.pi)) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
        dsimp [f]; ring
      rw [hdiff, Int.cast_neg, Int.cast_one, sub_neg_eq_add]
      have hnM : (M : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
      have hn2M : (n : ℝ) + 1 ≤ 3 * (M : ℝ) := by
        have : n + 1 ≤ 3 * M := by omega
        exact_mod_cast this
      have hlo : δ ≤ (t / (2 * Real.pi)) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) := by
        dsimp [δ]
        calc t / (21 * (M : ℝ)) = (t / 7) * (1 / (3 * (M : ℝ))) := by ring
          _ ≤ (t / (2 * Real.pi)) * (1 / ((n : ℝ) + 1)) := by
              refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
              · exact div_le_div_of_nonneg_left ht_pos.le (by positivity) hpi_hi.le
              · exact div_le_div_of_nonneg_left zero_le_one (by positivity) hn2M
          _ ≤ (t / (2 * Real.pi)) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) :=
              mul_le_mul_of_nonneg_left hst.1 (by positivity)
      have hhi : (t / (2 * Real.pi)) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 / 6 := by
        calc (t / (2 * Real.pi)) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
            ≤ (t / 6) * (1 / (M : ℝ)) := by
              refine mul_le_mul ?_ ?_ (by linarith [hst.1, show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]) (by positivity)
              · exact div_le_div_of_nonneg_left ht_pos.le (by norm_num) hpi_lo.le
              · exact hst.2.trans (div_le_div_of_nonneg_left zero_le_one hM_pos hnM)
          _ = (1 / 6) * (t / (M : ℝ)) := by ring
          _ ≤ (1 / 6) * 1 := by
              gcongr; exact (div_le_one hM_pos).mpr hreg1
          _ = 1 / 6 := by ring
      have hδ_small : δ ≤ 1 / 21 := by
        dsimp [δ]; rw [div_le_iff₀ (by positivity)]; nlinarith
      constructor <;> linarith
    · intro n hn1 _
      have h2 := log_diff2_ge n (by omega)
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2 := by positivity
      dsimp [f]
      have : (-(t / (2 * Real.pi)) * Real.log ((n + 2 : ℕ) : ℝ) - -(t / (2 * Real.pi)) * Real.log ((n + 1 : ℕ) : ℝ)) -
          (-(t / (2 * Real.pi)) * Real.log ((n + 1 : ℕ) : ℝ) - -(t / (2 * Real.pi)) * Real.log (n : ℝ)) =
          (t / (2 * Real.pi)) * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) -
            (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))) := by ring
      have hnn : 0 ≤ (t / (2 * Real.pi)) * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) -
            (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))) :=
        mul_nonneg (by positivity) (by linarith)
      linarith
  have hinvδ : 1 / δ = 21 * ((M : ℝ) / t) := by dsimp [δ]; field_simp [ht_pos.ne', hM_pos.ne']
  have hMt : (M : ℝ) / t ≤ (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by
    have hM12_hi : (M : ℝ) ^ (1 / 2 : ℝ) ≤ t ^ (5 / 6 : ℝ) := by
      calc (M : ℝ) ^ (1 / 2 : ℝ) ≤ (t ^ (5 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow hM_pos.le hM_hi (by norm_num)
        _ = t ^ (5 / 6 : ℝ) := by rw [← Real.rpow_mul ht_pos.le]; norm_num
    have hM_eq : (M : ℝ) = (M : ℝ) ^ (1 / 2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hM_pos]; norm_num
    have ht_le : t ^ (5 / 6 : ℝ) / t ≤ t ^ (1 / 6 : ℝ) := by
      rw [div_le_iff₀ ht_pos, ← Real.rpow_add_one ht_pos.ne']
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    calc (M : ℝ) / t = (M : ℝ) ^ (1 / 2 : ℝ) * ((M : ℝ) ^ (1 / 2 : ℝ) / t) := by
          conv_lhs => rw [hM_eq]
          ring
      _ ≤ (M : ℝ) ^ (1 / 2 : ℝ) * (t ^ (5 / 6 : ℝ) / t) := by gcongr
      _ ≤ (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by gcongr
  have h1_le : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by
    have hm : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast hM1) (by norm_num)
    have htt : (1 : ℝ) ≤ t ^ (1 / 6 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    nlinarith
  rw [hinvδ] at hkl
  linarith

lemma dyadic_exp_sum_reg2 {t : ℝ} (ht : 1000 ≤ t) {M b : ℕ}
    (hM1 : 1 ≤ M) (hb : b ≤ 2 * M)
    (hreg1 : (M : ℝ) < t) (hreg2 : t ^ (2 / 3 : ℝ) ≤ (M : ℝ)) :
    ‖∑ n ∈ Finset.Ico M b, e1 (-(t / (2 * Real.pi)) * Real.log n)‖ ≤
      160 * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by
  set f : ℕ → ℝ := fun n => -(t / (2 * Real.pi)) * Real.log n
  have ht_pos : 0 < t := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hpi_lo : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hpi_hi : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
  have ht16_pos : 0 < t ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos ht_pos _
  have ht23_pos : 0 < t ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ht_pos _
  have hM12_pos : 0 < (M : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hM_pos _
  set lam : ℝ := t / (63 * (M : ℝ) ^ 2)
  set L : ℝ := t / (6 * (M : ℝ))
  have hlam_pos : 0 < lam := by dsimp [lam]; positivity
  have hL_nn : 0 ≤ L := by dsimp [L]; positivity
  have hvdc : ‖∑ n ∈ Finset.Ico M b, e1 (f n)‖ ≤ (L + 2) * (13 + 5 / Real.sqrt lam) := by
    refine van_der_corput_k2_inc f M b lam L hlam_pos hL_nn ?_ ?_
    · intro n hn1 hn2
      have h2 := log_diff2_ge n (by omega)
      have hn3M : (n : ℝ) + 1 ≤ 3 * (M : ℝ) := by
        have : n + 1 ≤ 3 * M := by omega
        exact_mod_cast this
      have hstep_eq : (f (n + 2) - f (n + 1)) - (f (n + 1) - f n) =
          (t / (2 * Real.pi)) * ((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) -
            (Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ))) := by
        dsimp [f]; ring
      rw [hstep_eq]
      calc lam = (t / 7) * (1 / (3 * (M : ℝ)) ^ 2) := by dsimp [lam]; ring
        _ ≤ (t / (2 * Real.pi)) * (1 / ((n : ℝ) + 1) ^ 2) := by
            refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
            · exact div_le_div_of_nonneg_left ht_pos.le (by positivity) hpi_hi.le
            · exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by nlinarith)
        _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
    · intro hMb_lt
      have hstM := log_step_bounds M hM1
      have hstb := log_step_bounds (b - 1) (by omega)
      have hbm : b - 1 + 1 = b := by omega
      have hspan_eq : (f b - f (b - 1)) - (f (M + 1) - f M) =
          (t / (2 * Real.pi)) * (Real.log ((M + 1 : ℕ) : ℝ) - Real.log (M : ℝ)) -
          (t / (2 * Real.pi)) * (Real.log (b : ℝ) - Real.log ((b - 1 : ℕ) : ℝ)) := by
        dsimp [f]; ring
      rw [hspan_eq]
      have hsub_nn : 0 ≤ (t / (2 * Real.pi)) * (Real.log (b : ℝ) - Real.log ((b - 1 : ℕ) : ℝ)) := by
        have h1 := hstb.1
        rw [hbm] at h1
        exact mul_nonneg (by positivity) (by linarith [show (0 : ℝ) < 1 / (((b - 1 : ℕ) : ℝ) + 1) by positivity])
      have hhi : (t / (2 * Real.pi)) * (Real.log ((M + 1 : ℕ) : ℝ) - Real.log (M : ℝ)) ≤ L := by
        dsimp [L]
        calc (t / (2 * Real.pi)) * (Real.log ((M + 1 : ℕ) : ℝ) - Real.log (M : ℝ))
            ≤ (t / 6) * (1 / (M : ℝ)) := by
              refine mul_le_mul ?_ hstM.2 (by linarith [hstM.1, show (0 : ℝ) < 1 / ((M : ℝ) + 1) by positivity]) (by positivity)
              exact div_le_div_of_nonneg_left ht_pos.le (by norm_num) hpi_lo.le
          _ = t / (6 * (M : ℝ)) := by ring
      linarith
  have hL2 : L + 2 ≤ 3 * (t / (M : ℝ)) := by
    have hLeq : L = (1 / 6) * (t / (M : ℝ)) := by dsimp [L]; ring
    have h1 : (1 : ℝ) ≤ t / (M : ℝ) := (one_le_div hM_pos).mpr hreg1.le
    linarith
  have hsqrt_lam : 1 / Real.sqrt lam ≤ 8 * ((M : ℝ) / Real.sqrt t) := by
    dsimp [lam]
    rw [Real.sqrt_div ht_pos.le, Real.sqrt_mul (by norm_num), Real.sqrt_sq hM_pos.le]
    have hsq63 : Real.sqrt 63 ≤ 8 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    calc 1 / (Real.sqrt t / (Real.sqrt 63 * (M : ℝ)))
        = Real.sqrt 63 * ((M : ℝ) / Real.sqrt t) := by field_simp [hsqt_pos.ne']
      _ ≤ 8 * ((M : ℝ) / Real.sqrt t) := by gcongr
  have hM_ge_sqt : Real.sqrt t ≤ (M : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)).trans hreg2
  have h13 : 13 + 5 / Real.sqrt lam ≤ 53 * ((M : ℝ) / Real.sqrt t) := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) / Real.sqrt t := (one_le_div (Real.sqrt_pos.mpr ht_pos)).mpr hM_ge_sqt
    have h5 : 5 / Real.sqrt lam = 5 * (1 / Real.sqrt lam) := by ring
    linarith
  have hprod : (L + 2) * (13 + 5 / Real.sqrt lam) ≤ 159 * Real.sqrt t := by
    have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    calc (L + 2) * (13 + 5 / Real.sqrt lam)
        ≤ (3 * (t / (M : ℝ))) * (53 * ((M : ℝ) / Real.sqrt t)) :=
          mul_le_mul hL2 h13 (by positivity) (by positivity)
      _ = 159 * (t / Real.sqrt t) := by field_simp [hM_pos.ne', hsqt_pos.ne']; ring
      _ = 159 * Real.sqrt t := by
          congr 1; rw [div_eq_iff hsqt_pos.ne', Real.mul_self_sqrt ht_pos.le]
  have hsqt_le : Real.sqrt t ≤ (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by
    have hM12 : t ^ (1 / 3 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by
      calc t ^ (1 / 3 : ℝ) = (t ^ (2 / 3 : ℝ)) ^ (1 / 2 : ℝ) := by
            rw [← Real.rpow_mul ht_pos.le]; norm_num
        _ ≤ (M : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow ht23_pos.le hreg2 (by norm_num)
    rw [Real.sqrt_eq_rpow]
    calc t ^ (1 / 2 : ℝ) = t ^ (1 / 3 : ℝ) * t ^ (1 / 6 : ℝ) := by
          rw [← Real.rpow_add ht_pos]; norm_num
      _ ≤ (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by gcongr
  linarith [mul_nonneg hM12_pos.le ht16_pos.le]

lemma dyadic_exp_sum_reg3_shift {t : ℝ} (ht : 1000 ≤ t) {M b h : ℕ}
    (hM1 : 1 ≤ M) (hb : b ≤ 2 * M) (hreg0 : 4 * t ^ (1 / 3 : ℝ) < (M : ℝ))
    (hh1 : 1 ≤ h) (hh_lt_M : h < M) (hh_hi : (h : ℝ) ≤ (M : ℝ) / (2 * t ^ (1 / 3 : ℝ))) :
    ‖∑ n ∈ Finset.Ico M (b - h),
        e1 (-(t / (2 * Real.pi)) * Real.log ((n + h : ℕ) : ℝ) -
          -(t / (2 * Real.pi)) * Real.log (n : ℝ))‖ ≤
      52 * t ^ (1 / 3 : ℝ) +
        290 * (M : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt t * Real.sqrt (h : ℝ)) := by
  set f : ℕ → ℝ := fun n => -(t / (2 * Real.pi)) * Real.log n
  set gh : ℕ → ℝ := fun n => f (n + h) - f n
  have ht_pos : 0 < t := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh1
  have hpi_lo : (6 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hpi_hi : 2 * Real.pi < 7 := by linarith [Real.pi_lt_d2]
  have ht13_pos : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht_pos _
  have ht16_pos : 0 < t ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos ht_pos _
  set lam_h : ℝ := (h : ℝ) * t / (840 * (M : ℝ) ^ 3)
  set L_h : ℝ := (h : ℝ) * t / (6 * (M : ℝ) ^ 2)
  have hlam_h_pos : 0 < lam_h := by dsimp [lam_h]; positivity
  have hLh_nn : 0 ≤ L_h := by dsimp [L_h]; positivity
  have hvdc_h : ‖∑ n ∈ Finset.Ico M (b - h), e1 (gh n)‖ ≤
      (L_h + 2) * (13 + 5 / Real.sqrt lam_h) := by
    refine van_der_corput_k2_dec gh M (b - h) lam_h L_h hlam_h_pos hLh_nn ?_ ?_
    · intro n hn1 hn2
      have hn_lt : n < 2 * M := by omega
      have h3 := log_diff3_ge M n h hM1 hn1 hn_lt hh1 hh_lt_M
      have heq : (gh (n + 1) - gh n) - (gh (n + 2) - gh (n + 1)) =
          (t / (2 * Real.pi)) *
            (((Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) -
              (Real.log ((n + h + 1 : ℕ) : ℝ) - Real.log ((n + h : ℕ) : ℝ))) -
            ((Real.log ((n + 2 : ℕ) : ℝ) - Real.log ((n + 1 : ℕ) : ℝ)) -
              (Real.log ((n + h + 2 : ℕ) : ℝ) - Real.log ((n + h + 1 : ℕ) : ℝ)))) := by
        dsimp [gh, f]
        have c1 : (n + 1 + h : ℕ) = n + h + 1 := by omega
        have c2 : (n + 2 + h : ℕ) = n + h + 2 := by omega
        rw [c1, c2]; ring
      rw [heq]
      calc lam_h = (t / 7) * ((h : ℝ) / (120 * (M : ℝ) ^ 3)) := by dsimp [lam_h]; ring
        _ ≤ (t / (2 * Real.pi)) * ((h : ℝ) / (120 * (M : ℝ) ^ 3)) :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left ht_pos.le (by positivity) hpi_hi.le) (by positivity)
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    · intro hMbh
      have hM_bd := log_shift_diff_bounds M h hM1 hh1
      have hbh_bd := log_shift_diff_bounds (b - h - 1) h (by omega) hh1
      have h1eq : b - h - 1 + 1 = b - h := by omega
      have h2eq : b - h - 1 + h + 1 = b - h + h := by omega
      have hspan_eq : (gh (M + 1) - gh M) - (gh (b - h) - gh (b - h - 1)) =
          (t / (2 * Real.pi)) *
            ((Real.log ((M + 1 : ℕ) : ℝ) - Real.log (M : ℝ)) -
              (Real.log ((M + h + 1 : ℕ) : ℝ) - Real.log ((M + h : ℕ) : ℝ))) -
          (t / (2 * Real.pi)) *
            ((Real.log ((b - h - 1 + 1 : ℕ) : ℝ) - Real.log ((b - h - 1 : ℕ) : ℝ)) -
              (Real.log ((b - h - 1 + h + 1 : ℕ) : ℝ) - Real.log ((b - h - 1 + h : ℕ) : ℝ))) := by
        dsimp [gh, f]
        have c1 : (M + 1 + h : ℕ) = M + h + 1 := by omega
        rw [c1, h1eq, h2eq]; ring
      rw [hspan_eq]
      have htail_pos : 0 < (t / (2 * Real.pi)) *
          ((Real.log ((b - h - 1 + 1 : ℕ) : ℝ) - Real.log ((b - h - 1 : ℕ) : ℝ)) -
            (Real.log ((b - h - 1 + h + 1 : ℕ) : ℝ) - Real.log ((b - h - 1 + h : ℕ) : ℝ))) :=
        mul_pos (by positivity) hbh_bd.1
      have hlead : (t / (2 * Real.pi)) *
          ((Real.log ((M + 1 : ℕ) : ℝ) - Real.log (M : ℝ)) -
            (Real.log ((M + h + 1 : ℕ) : ℝ) - Real.log ((M + h : ℕ) : ℝ))) ≤ L_h := by
        dsimp [L_h]
        calc _ ≤ (t / 6) * ((h : ℝ) / (M : ℝ) ^ 2) := by
              refine mul_le_mul ?_ hM_bd.2 hM_bd.1.le (by positivity)
              exact div_le_div_of_nonneg_left ht_pos.le (by norm_num) hpi_lo.le
          _ = (h : ℝ) * t / (6 * (M : ℝ) ^ 2) := by ring
      linarith
  have hsq_lam : 5 / Real.sqrt lam_h ≤
      145 * (M : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt t * Real.sqrt (h : ℝ)) := by
    dsimp [lam_h]
    have hsq840 : Real.sqrt 840 ≤ 29 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hM3 : Real.sqrt ((M : ℝ) ^ 3) = (M : ℝ) ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; norm_num
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul hh_pos.le, Real.sqrt_mul (by norm_num), hM3]
    have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hsqh_pos : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr hh_pos
    calc 5 / (Real.sqrt (h : ℝ) * Real.sqrt t / (Real.sqrt 840 * (M : ℝ) ^ (3 / 2 : ℝ)))
        = 5 * Real.sqrt 840 * ((M : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt t * Real.sqrt (h : ℝ))) := by
          field_simp [hsqt_pos.ne', hsqh_pos.ne']
      _ ≤ 5 * 29 * ((M : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt t * Real.sqrt (h : ℝ))) := by gcongr
      _ = 145 * (M : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt t * Real.sqrt (h : ℝ)) := by ring
  have hT1 : L_h * 13 ≤ t ^ (1 / 3 : ℝ) := by
    dsimp [L_h]
    have h1 : (h : ℝ) * t / (6 * (M : ℝ) ^ 2) * 13 ≤
        ((M : ℝ) / (2 * t ^ (1 / 3 : ℝ))) * t / (6 * (M : ℝ) ^ 2) * 13 := by gcongr
    have h2 : ((M : ℝ) / (2 * t ^ (1 / 3 : ℝ))) * t / (6 * (M : ℝ) ^ 2) * 13 =
        (13 / 12) * (t / (t ^ (1 / 3 : ℝ) * (M : ℝ))) := by
      field_simp [hM_pos.ne', ht13_pos.ne']; ring
    have h3 : t / (t ^ (1 / 3 : ℝ) * (M : ℝ)) ≤ t ^ (1 / 3 : ℝ) / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have ht_eq : t = t ^ (1 / 3 : ℝ) * t ^ (1 / 3 : ℝ) * t ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; norm_num
      nlinarith [mul_pos ht13_pos ht13_pos]
    linarith
  have hT2 : L_h * (145 * (M : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt t * Real.sqrt (h : ℝ))) ≤
      25 * t ^ (1 / 3 : ℝ) := by
    dsimp [L_h]
    have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hsqh_pos : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr hh_pos
    have hsqM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    have hM_pow : (M : ℝ) ^ (3 / 2 : ℝ) / (M : ℝ) ^ 2 = 1 / Real.sqrt (M : ℝ) := by
      rw [Real.sqrt_eq_rpow, div_eq_div_iff (by positivity) (by positivity), one_mul,
        ← Real.rpow_add hM_pos]
      norm_num
    have hdiv_h : (h : ℝ) / Real.sqrt (h : ℝ) = Real.sqrt (h : ℝ) := by
      rw [div_eq_iff hsqh_pos.ne', Real.mul_self_sqrt hh_pos.le]
    have hdiv_t : t / Real.sqrt t = Real.sqrt t := by
      rw [div_eq_iff hsqt_pos.ne', Real.mul_self_sqrt ht_pos.le]
    have hsimp : (h : ℝ) * t / (6 * (M : ℝ) ^ 2) *
        (145 * (M : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt t * Real.sqrt (h : ℝ))) =
        (145 / 6) * (Real.sqrt (h : ℝ) * Real.sqrt t / Real.sqrt (M : ℝ)) := by
      calc (h : ℝ) * t / (6 * (M : ℝ) ^ 2) *
            (145 * (M : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt t * Real.sqrt (h : ℝ)))
          = (145 / 6) * (((h : ℝ) / Real.sqrt (h : ℝ)) * (t / Real.sqrt t) *
              ((M : ℝ) ^ (3 / 2 : ℝ) / (M : ℝ) ^ 2)) := by ring
        _ = (145 / 6) * (Real.sqrt (h : ℝ) * Real.sqrt t * (1 / Real.sqrt (M : ℝ))) := by
            rw [hdiv_h, hdiv_t, hM_pow]
        _ = _ := by ring
    rw [hsimp]
    have hsqh_le : Real.sqrt (h : ℝ) ≤ Real.sqrt (M : ℝ) / t ^ (1 / 6 : ℝ) := by
      calc Real.sqrt (h : ℝ) ≤ Real.sqrt ((M : ℝ) / (2 * t ^ (1 / 3 : ℝ))) :=
            Real.sqrt_le_sqrt hh_hi
        _ ≤ Real.sqrt ((M : ℝ) / t ^ (1 / 3 : ℝ)) :=
            Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hM_pos.le ht13_pos (by linarith))
        _ = Real.sqrt (M : ℝ) / Real.sqrt (t ^ (1 / 3 : ℝ)) := Real.sqrt_div hM_pos.le _
        _ = Real.sqrt (M : ℝ) / t ^ (1 / 6 : ℝ) := by
            congr 1; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le]; norm_num
    have hratio : Real.sqrt (h : ℝ) * Real.sqrt t / Real.sqrt (M : ℝ) ≤ t ^ (1 / 3 : ℝ) := by
      calc Real.sqrt (h : ℝ) * Real.sqrt t / Real.sqrt (M : ℝ)
          ≤ (Real.sqrt (M : ℝ) / t ^ (1 / 6 : ℝ)) * Real.sqrt t / Real.sqrt (M : ℝ) := by gcongr
        _ = Real.sqrt t / t ^ (1 / 6 : ℝ) := by field_simp [hsqM_pos.ne', ht16_pos.ne']
        _ = t ^ (1 / 3 : ℝ) := by
            rw [Real.sqrt_eq_rpow, div_eq_iff ht16_pos.ne', ← Real.rpow_add ht_pos]; norm_num
    linarith
  have hT3 : (26 : ℝ) ≤ 26 * t ^ (1 / 3 : ℝ) := by
    have : (1 : ℝ) ≤ t ^ (1 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
    linarith
  have hmul : (L_h + 2) * (13 + 5 / Real.sqrt lam_h) ≤
      (L_h + 2) * (13 + 145 * (M : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt t * Real.sqrt (h : ℝ))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hexp : (L_h + 2) * (13 + 145 * (M : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt t * Real.sqrt (h : ℝ))) =
      L_h * 13 + L_h * (145 * (M : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt t * Real.sqrt (h : ℝ))) +
      26 + 290 * (M : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt t * Real.sqrt (h : ℝ)) := by ring
  exact hvdc_h.trans (hmul.trans (by rw [hexp]; linarith))

lemma dyadic_exp_sum_reg3 {t : ℝ} (ht : 1000 ≤ t) {M b : ℕ}
    (hM1 : 1 ≤ M) (hMb : M ≤ b) (hb : b ≤ 2 * M)
    (hreg0 : 4 * t ^ (1 / 3 : ℝ) < (M : ℝ)) (hreg2 : (M : ℝ) < t ^ (2 / 3 : ℝ)) :
    ‖∑ n ∈ Finset.Ico M b, e1 (-(t / (2 * Real.pi)) * Real.log n)‖ ≤
      160 * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by
  set f : ℕ → ℝ := fun n => -(t / (2 * Real.pi)) * Real.log n
  have ht_pos : 0 < t := by linarith
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have ht13_pos : 0 < t ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos ht_pos _
  have ht16_pos : 0 < t ^ (1 / 6 : ℝ) := Real.rpow_pos_of_pos ht_pos _
  have hM12_pos : 0 < (M : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hM_pos _
  set H : ℕ := ⌊(M : ℝ) / (2 * t ^ (1 / 3 : ℝ))⌋₊
  have hratio_ge2 : (2 : ℝ) ≤ (M : ℝ) / (2 * t ^ (1 / 3 : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hH_ge2 : 2 ≤ H := Nat.le_floor hratio_ge2
  have hH_pos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast (by omega : 0 < H)
  have hH_hi : (H : ℝ) ≤ (M : ℝ) / (2 * t ^ (1 / 3 : ℝ)) := Nat.floor_le (by positivity)
  have hH_lo : (M : ℝ) / (4 * t ^ (1 / 3 : ℝ)) ≤ (H : ℝ) := by
    have hlt := Nat.lt_floor_add_one ((M : ℝ) / (2 * t ^ (1 / 3 : ℝ)))
    have hH2R : (2 : ℝ) ≤ (H : ℝ) := by exact_mod_cast hH_ge2
    have hhalf : (M : ℝ) / (4 * t ^ (1 / 3 : ℝ)) = (1 / 2) * ((M : ℝ) / (2 * t ^ (1 / 3 : ℝ))) := by ring
    dsimp [H] at hlt ⊢
    linarith
  have hH_lt_M : H < M := by
    have ht13_gt1 : (1 : ℝ) < t ^ (1 / 3 : ℝ) := Real.one_lt_rpow (by linarith) (by norm_num)
    have hlt : (H : ℝ) < (M : ℝ) := by
      have : (M : ℝ) / (2 * t ^ (1 / 3 : ℝ)) < (M : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      linarith
    exact_mod_cast hlt
  have hA := weyl_A_process f M b H hMb (by omega)
  have hsum_Sh : ∑ h ∈ Finset.Ico 1 H,
      ‖∑ n ∈ Finset.Ico M (b - h), e1 (f (n + h) - f n)‖ ≤
      52 * (H : ℝ) * t ^ (1 / 3 : ℝ) +
        580 * (M : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (H : ℝ) / Real.sqrt t := by
    have hSh : ∀ h ∈ Finset.Ico 1 H,
        ‖∑ n ∈ Finset.Ico M (b - h), e1 (f (n + h) - f n)‖ ≤
          52 * t ^ (1 / 3 : ℝ) +
            290 * (M : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt t * Real.sqrt (h : ℝ)) := by
      intro h hh
      simp only [Finset.mem_Ico] at hh
      exact dyadic_exp_sum_reg3_shift ht hM1 hb hreg0 hh.1 (by omega)
        ((by exact_mod_cast hh.2.le : (h : ℝ) ≤ (H : ℝ)).trans hH_hi)
    calc ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico M (b - h), e1 (f (n + h) - f n)‖
        ≤ ∑ h ∈ Finset.Ico 1 H,
            (52 * t ^ (1 / 3 : ℝ) +
              290 * (M : ℝ) ^ (3 / 2 : ℝ) / (Real.sqrt t * Real.sqrt (h : ℝ))) :=
          Finset.sum_le_sum hSh
      _ = (∑ _h ∈ Finset.Ico 1 H, 52 * t ^ (1 / 3 : ℝ)) +
            (290 * (M : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt t) *
              ∑ h ∈ Finset.Ico 1 H, (1 / Real.sqrt (h : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun h _ => by ring
      _ ≤ 52 * (H : ℝ) * t ^ (1 / 3 : ℝ) +
            (290 * (M : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt t) * (2 * Real.sqrt (H : ℝ)) := by
          refine add_le_add ?_ (mul_le_mul_of_nonneg_left (sum_inv_sqrt_le H) (by positivity))
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
          have : ((H - 1 : ℕ) : ℝ) ≤ (H : ℝ) := by exact_mod_cast Nat.sub_le H 1
          nlinarith
      _ = _ := by ring
  have hfac_le : (((b - M + H : ℕ) : ℝ) / (H : ℝ)) ≤ 2 * (M : ℝ) / (H : ℝ) := by
    refine div_le_div_of_nonneg_right ?_ hH_pos.le
    have : b - M + H ≤ 2 * M := by omega
    exact_mod_cast this
  have hbM_le : ((b - M : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : b - M ≤ M)
  have hterm_diag : (2 * (M : ℝ) / (H : ℝ)) * (M : ℝ) ≤ 8 * (M : ℝ) * t ^ (1 / 3 : ℝ) := by
    have hMH : (M : ℝ) / (H : ℝ) ≤ 4 * t ^ (1 / 3 : ℝ) := by
      rw [div_le_iff₀ hH_pos]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * t ^ (1 / 3 : ℝ))).mp hH_lo
      linarith
    calc (2 * (M : ℝ) / (H : ℝ)) * (M : ℝ) = 2 * (M : ℝ) * ((M : ℝ) / (H : ℝ)) := by ring
      _ ≤ 2 * (M : ℝ) * (4 * t ^ (1 / 3 : ℝ)) := by gcongr
      _ = 8 * (M : ℝ) * t ^ (1 / 3 : ℝ) := by ring
  have hterm_off2 : (2 * (M : ℝ) / (H : ℝ)) *
      (2 * (580 * (M : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (H : ℝ) / Real.sqrt t)) ≤
      4640 * (M : ℝ) * t ^ (1 / 3 : ℝ) := by
    have hsqH_pos : 0 < Real.sqrt (H : ℝ) := Real.sqrt_pos.mpr hH_pos
    have hsqt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hsqM_pos : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr hM_pos
    have hH_sq : (H : ℝ) = Real.sqrt (H : ℝ) * Real.sqrt (H : ℝ) := (Real.mul_self_sqrt hH_pos.le).symm
    have hinv_sqH : 1 / Real.sqrt (H : ℝ) ≤ 2 * t ^ (1 / 6 : ℝ) / Real.sqrt (M : ℝ) := by
      have hsq_lo : Real.sqrt (M : ℝ) / (2 * t ^ (1 / 6 : ℝ)) ≤ Real.sqrt (H : ℝ) := by
        calc Real.sqrt (M : ℝ) / (2 * t ^ (1 / 6 : ℝ))
            = Real.sqrt ((M : ℝ) / (4 * t ^ (1 / 3 : ℝ))) := by
              rw [Real.sqrt_div hM_pos.le, Real.sqrt_mul (by norm_num)]
              have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
              have ht16 : Real.sqrt (t ^ (1 / 3 : ℝ)) = t ^ (1 / 6 : ℝ) := by
                rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht_pos.le]; norm_num
              rw [h4, ht16]
          _ ≤ Real.sqrt (H : ℝ) := Real.sqrt_le_sqrt hH_lo
      rw [div_le_div_iff₀ hsqH_pos hsqM_pos]
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * t ^ (1 / 6 : ℝ))).mp hsq_lo
      linarith
    have hM52 : (M : ℝ) * (M : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (M : ℝ) = (M : ℝ) ^ 2 := by
      rw [Real.sqrt_eq_rpow, div_eq_iff hM12_pos.ne']
      calc (M : ℝ) * (M : ℝ) ^ (3 / 2 : ℝ)
          = (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (3 / 2 : ℝ) := by rw [Real.rpow_one]
        _ = (M : ℝ) ^ (5 / 2 : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
        _ = (M : ℝ) ^ (2 : ℝ) * (M : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hM_pos]; norm_num
        _ = (M : ℝ) ^ 2 * (M : ℝ) ^ (1 / 2 : ℝ) := by rw [Real.rpow_two]
    have hM_t : (M : ℝ) ^ 2 * (t ^ (1 / 6 : ℝ) / Real.sqrt t) ≤ (M : ℝ) * t ^ (1 / 3 : ℝ) := by
      have hrat : t ^ (1 / 6 : ℝ) / Real.sqrt t = 1 / t ^ (1 / 3 : ℝ) := by
        rw [Real.sqrt_eq_rpow, div_eq_div_iff (Real.rpow_pos_of_pos ht_pos _).ne' ht13_pos.ne',
          one_mul, ← Real.rpow_add ht_pos]; norm_num
      rw [hrat]
      have : (M : ℝ) * ((M : ℝ) / t ^ (1 / 3 : ℝ)) ≤ (M : ℝ) * t ^ (1 / 3 : ℝ) := by
        gcongr
        rw [div_le_iff₀ ht13_pos, ← Real.rpow_add ht_pos]
        norm_num
        exact hreg2.le
      linarith [show (M : ℝ) ^ 2 * (1 / t ^ (1 / 3 : ℝ)) = (M : ℝ) * ((M : ℝ) / t ^ (1 / 3 : ℝ)) by ring]
    have hsqH_div : Real.sqrt (H : ℝ) / (H : ℝ) = 1 / Real.sqrt (H : ℝ) := by
      rw [div_eq_div_iff hH_pos.ne' hsqH_pos.ne', one_mul, Real.mul_self_sqrt hH_pos.le]
    calc (2 * (M : ℝ) / (H : ℝ)) *
          (2 * (580 * (M : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (H : ℝ) / Real.sqrt t))
        = 2320 * ((M : ℝ) * (M : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt t) * (Real.sqrt (H : ℝ) / (H : ℝ)) := by ring
      _ = 2320 * ((M : ℝ) * (M : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt t) * (1 / Real.sqrt (H : ℝ)) := by rw [hsqH_div]
      _ ≤ 2320 * ((M : ℝ) * (M : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt t) * (2 * t ^ (1 / 6 : ℝ) / Real.sqrt (M : ℝ)) := by
          gcongr
      _ = 4640 * (((M : ℝ) * (M : ℝ) ^ (3 / 2 : ℝ) / Real.sqrt (M : ℝ)) * (t ^ (1 / 6 : ℝ) / Real.sqrt t)) := by ring
      _ = 4640 * ((M : ℝ) ^ 2 * (t ^ (1 / 6 : ℝ) / Real.sqrt t)) := by rw [hM52]
      _ ≤ 4640 * ((M : ℝ) * t ^ (1 / 3 : ℝ)) := by gcongr
      _ = 4640 * (M : ℝ) * t ^ (1 / 3 : ℝ) := by ring
  have hsq_bound : ‖∑ n ∈ Finset.Ico M b, e1 (f n)‖ ^ 2 ≤
      (160 * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ)) ^ 2 := by
    have hinner : ((b - M : ℕ) : ℝ) +
        2 * ∑ h ∈ Finset.Ico 1 H, ‖∑ n ∈ Finset.Ico M (b - h), e1 (f (n + h) - f n)‖ ≤
        (M : ℝ) + 2 * (52 * (H : ℝ) * t ^ (1 / 3 : ℝ) +
          580 * (M : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (H : ℝ) / Real.sqrt t) := by
      linarith
    have h1 : ‖∑ n ∈ Finset.Ico M b, e1 (f n)‖ ^ 2 ≤
        (2 * (M : ℝ) / (H : ℝ)) *
          ((M : ℝ) + 2 * (52 * (H : ℝ) * t ^ (1 / 3 : ℝ) +
            580 * (M : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (H : ℝ) / Real.sqrt t)) := by
      refine hA.trans ?_
      exact mul_le_mul hfac_le hinner (by positivity) (by positivity)
    have h2 : (2 * (M : ℝ) / (H : ℝ)) *
        ((M : ℝ) + 2 * (52 * (H : ℝ) * t ^ (1 / 3 : ℝ) +
          580 * (M : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (H : ℝ) / Real.sqrt t)) =
        (2 * (M : ℝ) / (H : ℝ)) * (M : ℝ) +
        208 * (M : ℝ) * t ^ (1 / 3 : ℝ) +
        (2 * (M : ℝ) / (H : ℝ)) * (2 * (580 * (M : ℝ) ^ (3 / 2 : ℝ) * Real.sqrt (H : ℝ) / Real.sqrt t)) := by
      field_simp [hH_pos.ne']; ring
    have hrhs : (160 * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ)) ^ 2 =
        25600 * (M : ℝ) * t ^ (1 / 3 : ℝ) := by
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((M : ℝ) ^ _), ← Real.rpow_mul hM_pos.le,
        ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul ht_pos.le]
      norm_num
    rw [hrhs]
    have hpos_Mt : 0 ≤ (M : ℝ) * t ^ (1 / 3 : ℝ) := by positivity
    linarith
  nlinarith [norm_nonneg (∑ n ∈ Finset.Ico M b, e1 (f n)), mul_nonneg hM12_pos.le ht16_pos.le]

lemma dyadic_exp_sum_bound {t : ℝ} (ht : 1000 ≤ t) {M b : ℕ}
    (hM1 : 1 ≤ M) (hM_hi : (M : ℝ) ≤ t ^ (5 / 3 : ℝ)) (hMb : M ≤ b) (hb : b ≤ 2 * M) :
    ‖∑ n ∈ Finset.Ico M b, e1 (-(t / (2 * Real.pi)) * Real.log n)‖ ≤
      160 * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ) := by
  by_cases hreg0 : (M : ℝ) ≤ 4 * t ^ (1 / 3 : ℝ)
  · exact dyadic_exp_sum_reg0 ht hM1 hMb hb hreg0
  push Not at hreg0
  by_cases hreg1 : t ≤ (M : ℝ)
  · exact dyadic_exp_sum_reg1 ht hM1 hM_hi hb hreg1
  push Not at hreg1
  by_cases hreg2 : t ^ (2 / 3 : ℝ) ≤ (M : ℝ)
  · exact dyadic_exp_sum_reg2 ht hM1 hb hreg1 hreg2
  push Not at hreg2
  exact dyadic_exp_sum_reg3 ht hM1 hMb hb hreg0 hreg2

/- ### 6. Abel Summation & Dyadic Partial Sum of Zeta -/

lemma abel_inv_sqrt_sum (a : ℕ → ℂ) (M b : ℕ) (hM : 1 ≤ M) (hMb : M ≤ b) (B : ℝ) (hB : 0 ≤ B)
    (hpart : ∀ c, M ≤ c → c ≤ b → ‖∑ n ∈ Finset.Ico M c, a n‖ ≤ B) :
    ‖∑ n ∈ Finset.Ico M b, (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * a n‖ ≤
      (M : ℝ) ^ (-(1 / 2 : ℝ)) * B := by
  by_cases hlt : M < b
  · set w : ℕ → ℝ := fun n => (n : ℝ) ^ (-(1 / 2 : ℝ))
    set S : ℕ → ℂ := fun k => ∑ n ∈ Finset.Ico M k, a n
    have hident : ∑ n ∈ Finset.Ico M b, ((w n : ℝ) : ℂ) * a n =
        ((w (b - 1) : ℝ) : ℂ) * S b +
          ∑ n ∈ Finset.Ico M (b - 1), (((w n - w (n + 1) : ℝ) : ℂ) * S (n + 1)) := by
      clear hMb hpart
      induction b, hlt using Nat.le_induction with
      | base =>
        rw [Nat.succ_sub_one, Finset.Ico_self, Finset.sum_empty, add_zero]
        have hIco : Finset.Ico M M.succ = {M} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        dsimp [S]
        rw [hIco, Finset.sum_singleton, Finset.sum_singleton]
      | succ k hk ih =>
        have hsplit1 : Finset.Ico M (k + 1) = insert k (Finset.Ico M k) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hsplit2 : Finset.Ico M k = insert (k - 1) (Finset.Ico M (k - 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit1, Finset.sum_insert (by simp), Nat.add_sub_cancel,
          ih, hsplit2, Finset.sum_insert (by simp)]
        have hkm : k - 1 + 1 = k := by omega
        have hSk : S (k + 1) = a k + S k := by
          dsimp [S]; rw [hsplit1, Finset.sum_insert (by simp)]
        rw [hkm, hSk]
        push_cast
        ring
    rw [hident]
    have hw_nn : ∀ n, 1 ≤ n → 0 ≤ w n := fun n _ => Real.rpow_nonneg (Nat.cast_nonneg n) _
    have hw_dec : ∀ n, 1 ≤ n → w (n + 1) ≤ w n := by
      intro n hn
      dsimp [w]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      exact Real.rpow_le_rpow_of_nonpos hn_pos (by push_cast; linarith) (by norm_num)
    have htri : ‖((w (b - 1) : ℝ) : ℂ) * S b +
        ∑ n ∈ Finset.Ico M (b - 1), (((w n - w (n + 1) : ℝ) : ℂ) * S (n + 1))‖ ≤
        w (b - 1) * B + ∑ n ∈ Finset.Ico M (b - 1), (w n - w (n + 1)) * B := by
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw_nn (b - 1) (by omega))]
        exact mul_le_mul_of_nonneg_left (hpart b hMb le_rfl) (hw_nn (b - 1) (by omega))
      · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
        simp only [Finset.mem_Ico] at hn
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (hw_dec n (by omega)))]
        exact mul_le_mul_of_nonneg_left (hpart (n + 1) (by omega) (by omega))
          (sub_nonneg.mpr (hw_dec n (by omega)))
    have htele : w (b - 1) + ∑ n ∈ Finset.Ico M (b - 1), (w n - w (n + 1)) = w M := by
      clear hMb hpart hident htri
      induction b, hlt using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        have hsplit : Finset.Ico M k = insert (k - 1) (Finset.Ico M (k - 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [Nat.add_sub_cancel, hsplit, Finset.sum_insert (by simp)]
        have hkm : k - 1 + 1 = k := by omega
        rw [hkm]
        linarith
    refine htri.trans_eq ?_
    rw [← Finset.sum_mul, ← add_mul, htele]
  · have hemp : Finset.Ico M b = ∅ := Finset.Ico_eq_empty hlt
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity

lemma dyadic_zeta_partial_sum {t : ℝ} (ht : 1000 ≤ t) :
    let N := ⌊t ^ (5 / 3 : ℝ)⌋₊
    ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-(1 / 2 + Complex.I * (t : ℂ)))‖ ≤
      640 * t ^ (1 / 6 : ℝ) * Real.log t := by
  intro N
  have ht_pos : 0 < t := by linarith
  have ht53_ge : (1 : ℝ) ≤ t ^ (5 / 3 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast ht53_ge)
  have hN_le : (N : ℝ) ≤ t ^ (5 / 3 : ℝ) := Nat.floor_le (by positivity)
  set K : ℕ := Nat.log 2 N
  have h2K_le : 2 ^ K ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hN_lt : N < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  -- Partition Finset.Icc 1 N into disjoint dyadic intervals Ico (2^j) (min (2^(j+1)) (N+1))
  have hpart : Finset.Icc 1 N =
      (Finset.range (K + 1)).biUnion (fun j => Finset.Ico (2 ^ j) (min (2 ^ (j + 1)) (N + 1))) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico, lt_min_iff]
    constructor
    · intro ⟨hn1, hnN⟩
      refine ⟨Nat.log 2 n, ?_, Nat.pow_log_le_self 2 (by omega),
        Nat.lt_pow_succ_log_self (by norm_num) n, by omega⟩
      exact Nat.lt_succ_of_le (Nat.log_mono_right hnN)
    · rintro ⟨j, _, hlo, _, hhi⟩
      exact ⟨le_trans (Nat.one_le_pow j 2 (by norm_num)) hlo, by omega⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (K + 1) : Set ℕ)
      (fun j => Finset.Ico (2 ^ j) (min (2 ^ (j + 1)) (N + 1))) := by
    intro j1 _ j2 _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    simp only [Finset.mem_Ico, lt_min_iff] at hn1 hn2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : 2 ^ (j1 + 1) ≤ 2 ^ j2 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · have : 2 ^ (j2 + 1) ≤ 2 ^ j1 := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
  rw [hpart, Finset.sum_biUnion hdisj]
  have hblock : ∀ j ∈ Finset.range (K + 1),
      ‖∑ n ∈ Finset.Ico (2 ^ j) (min (2 ^ (j + 1)) (N + 1)),
          (n : ℂ) ^ (-(1 / 2 + Complex.I * (t : ℂ)))‖ ≤
        160 * t ^ (1 / 6 : ℝ) := by
    intro j hj
    rw [Finset.mem_range] at hj
    set M := 2 ^ j
    set b := min (2 ^ (j + 1)) (N + 1)
    have hM1 : 1 ≤ M := Nat.one_le_pow j 2 (by norm_num)
    have hM_le_N : M ≤ N := le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h2K_le
    have hM_hi : (M : ℝ) ≤ t ^ (5 / 3 : ℝ) :=
      le_trans (by exact_mod_cast hM_le_N) hN_le
    have hMb : M ≤ b := le_min (Nat.pow_le_pow_right (by norm_num) (by omega)) (by omega)
    have hb2M : b ≤ 2 * M := by
      have : 2 ^ (j + 1) = 2 * M := by dsimp [M]; ring
      exact le_trans (min_le_left _ _) (le_of_eq this)
    have hrew : ∑ n ∈ Finset.Ico M b, (n : ℂ) ^ (-(1 / 2 + Complex.I * (t : ℂ))) =
        ∑ n ∈ Finset.Ico M b,
          (((n : ℝ) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * e1 (-(t / (2 * Real.pi)) * Real.log n) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      exact nat_cpow_neg_half_add_I_mul n (by simp only [Finset.mem_Ico] at hn; omega) t
    rw [hrew]
    have habel := abel_inv_sqrt_sum (fun n => e1 (-(t / (2 * Real.pi)) * Real.log n)) M b hM1 hMb
      (160 * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ)) (by positivity)
      (fun c hc1 hc2 => dyadic_exp_sum_bound ht hM1 hM_hi hc1 (hc2.trans hb2M))
    refine habel.trans_eq ?_
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hcancel : (M : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ) ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hM_pos]; norm_num
    calc (M : ℝ) ^ (-(1 / 2 : ℝ)) * (160 * (M : ℝ) ^ (1 / 2 : ℝ) * t ^ (1 / 6 : ℝ))
        = 160 * ((M : ℝ) ^ (-(1 / 2 : ℝ)) * (M : ℝ) ^ (1 / 2 : ℝ)) * t ^ (1 / 6 : ℝ) := by ring
      _ = 160 * t ^ (1 / 6 : ℝ) := by rw [hcancel, mul_one]
  -- Bound K + 1 ≤ 4 * log t
  have hK_le : ((K + 1 : ℕ) : ℝ) ≤ 4 * Real.log t := by
    have h2K_r : (2 : ℝ) ^ K ≤ t ^ (5 / 3 : ℝ) :=
      le_trans (by exact_mod_cast h2K_le) hN_le
    have hlog := Real.log_le_log (by positivity) h2K_r
    rw [Real.log_pow, Real.log_rpow ht_pos] at hlog
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogt : (6 : ℝ) < Real.log t := by
      have h1000 : (2 : ℝ) ^ (9 : ℕ) < t := by norm_num; linarith
      have h2 := Real.log_lt_log (by positivity) h1000
      rw [Real.log_pow] at h2
      push_cast at h2
      linarith [Real.log_two_gt_d9]
    have hKR : (K : ℝ) ≤ (10 / 3) * Real.log t := by nlinarith
    push_cast
    linarith
  calc ‖∑ j ∈ Finset.range (K + 1),
          ∑ n ∈ Finset.Ico (2 ^ j) (min (2 ^ (j + 1)) (N + 1)),
            (n : ℂ) ^ (-(1 / 2 + Complex.I * (t : ℂ)))‖
      ≤ ∑ j ∈ Finset.range (K + 1),
          ‖∑ n ∈ Finset.Ico (2 ^ j) (min (2 ^ (j + 1)) (N + 1)),
            (n : ℂ) ^ (-(1 / 2 + Complex.I * (t : ℂ)))‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range (K + 1), (160 * t ^ (1 / 6 : ℝ)) := Finset.sum_le_sum hblock
    _ = ((K + 1 : ℕ) : ℝ) * (160 * t ^ (1 / 6 : ℝ)) := by simp
    _ ≤ (4 * Real.log t) * (160 * t ^ (1 / 6 : ℝ)) := by
        exact mul_le_mul_of_nonneg_right hK_le (by positivity)
    _ = 640 * t ^ (1 / 6 : ℝ) * Real.log t := by ring

/- ### 7. Main Theorem: Elementary Weyl Subconvexity Bound on Re(s) = 1/2 -/

lemma weyl_subconvexity_large {t : ℝ} (ht : 1000 ≤ t) :
    ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ ≤
      650 * (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2) := by
  have ht_pos : 0 < t := by linarith
  set s : ℂ := 1 / 2 + Complex.I * (t : ℂ)
  set N : ℕ := ⌊t ^ (5 / 3 : ℝ)⌋₊
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs_ne1 : s ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp [s] at this; linarith
  have ht53_ge : (2 : ℝ) ≤ t ^ (5 / 3 : ℝ) := by
    calc (2 : ℝ) ≤ t ^ (1 : ℝ) := by rw [Real.rpow_one]; linarith
      _ ≤ t ^ (5 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast (by linarith : (1 : ℝ) ≤ t ^ (5 / 3 : ℝ)))
  have hN_hi : (N : ℝ) ≤ t ^ (5 / 3 : ℝ) := Nat.floor_le (by positivity)
  have hN_lo : t ^ (5 / 3 : ℝ) / 2 ≤ (N : ℝ) := by
    have hlt := Nat.lt_floor_add_one (t ^ (5 / 3 : ℝ))
    dsimp [N] at hlt ⊢; linarith
  have hEM := RiemannZeta.norm_riemannZeta_sub_sum_le hN1 (by rw [hs_re]; norm_num) hs_ne1
  have htri : ‖riemannZeta s‖ ≤
      ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ +
        (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ + ‖s‖ / s.re * (N : ℝ) ^ (-s.re) := by
    have := norm_le_norm_sub_add (riemannZeta s) (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s))
    linarith
  have hmain := dyadic_zeta_partial_sum ht
  have htail1 : (N : ℝ) ^ (1 - s.re) / ‖s - 1‖ ≤ 1 := by
    rw [hs_re, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    have hN12 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ t ^ (5 / 6 : ℝ) := by
      calc (N : ℝ) ^ (1 / 2 : ℝ) ≤ (t ^ (5 / 3 : ℝ)) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (Nat.cast_nonneg N) hN_hi (by norm_num)
        _ = t ^ (5 / 6 : ℝ) := by rw [← Real.rpow_mul ht_pos.le]; norm_num
    have hs1 : t ≤ ‖s - 1‖ := by
      have := Complex.abs_im_le_norm (s - 1)
      simp only [Complex.sub_im, Complex.one_im, sub_zero, hs_im, abs_of_pos ht_pos] at this
      exact this
    have ht56_le : t ^ (5 / 6 : ℝ) ≤ t := by
      calc t ^ (5 / 6 : ℝ) ≤ t ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = t := Real.rpow_one t
    calc (N : ℝ) ^ (1 / 2 : ℝ) / ‖s - 1‖ ≤ t ^ (5 / 6 : ℝ) / t :=
          div_le_div₀ (by positivity) hN12 ht_pos hs1
      _ ≤ 1 := (div_le_one ht_pos).mpr ht56_le
  have htail2 : ‖s‖ / s.re * (N : ℝ) ^ (-s.re) ≤ 8 * t ^ (1 / 6 : ℝ) := by
    rw [hs_re]
    have hs_le : ‖s‖ ≤ 2 * t := by
      have := Complex.norm_le_abs_re_add_abs_im s
      rw [hs_re, hs_im, abs_of_pos ht_pos, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this
      linarith
    have hNneg : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * t ^ (-(5 / 6 : ℝ)) := by
      have h1 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (t ^ (5 / 3 : ℝ) / 2) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hN_lo (by norm_num)
      have h2 : (t ^ (5 / 3 : ℝ) / 2) ^ (-(1 / 2 : ℝ)) =
          (2 : ℝ) ^ (1 / 2 : ℝ) * t ^ (-(5 / 6 : ℝ)) := by
        rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul ht_pos.le,
          Real.rpow_neg (by norm_num), div_inv_eq_mul]
        norm_num; ring
      have h2le : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ 2 := by
        calc (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2
      have htp : 0 ≤ t ^ (-(5 / 6 : ℝ)) := Real.rpow_nonneg ht_pos.le _
      nlinarith
    have hmul : (2 * t) / (1 / 2) * (2 * t ^ (-(5 / 6 : ℝ))) = 8 * t ^ (1 / 6 : ℝ) := by
      have ht_pow : t * t ^ (-(5 / 6 : ℝ)) = t ^ (1 / 6 : ℝ) := by
        calc t * t ^ (-(5 / 6 : ℝ)) = t ^ (1 : ℝ) * t ^ (-(5 / 6 : ℝ)) := by rw [Real.rpow_one]
          _ = t ^ (1 / 6 : ℝ) := by rw [← Real.rpow_add ht_pos]; norm_num
      calc (2 * t) / (1 / 2) * (2 * t ^ (-(5 / 6 : ℝ))) = 8 * (t * t ^ (-(5 / 6 : ℝ))) := by ring
        _ = 8 * t ^ (1 / 6 : ℝ) := by rw [ht_pow]
    calc ‖s‖ / (1 / 2) * (N : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ (2 * t) / (1 / 2) * (2 * t ^ (-(5 / 6 : ℝ))) := by
          refine mul_le_mul (div_le_div_of_nonneg_right hs_le (by norm_num)) hNneg
            (Real.rpow_nonneg (Nat.cast_nonneg N) _) (by positivity)
      _ = 8 * t ^ (1 / 6 : ℝ) := hmul
  have hlogt : (1 : ℝ) ≤ Real.log t := by
    have : Real.exp 1 ≤ t := by linarith [Real.exp_one_lt_d9]
    have h := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at h
  have ht16 : (1 : ℝ) ≤ t ^ (1 / 6 : ℝ) := Real.one_le_rpow (by linarith) (by norm_num)
  have htot : ‖riemannZeta s‖ ≤ 650 * t ^ (1 / 6 : ℝ) * Real.log t := by
    have : (1 : ℝ) ≤ t ^ (1 / 6 : ℝ) * Real.log t := by nlinarith
    have : 8 * t ^ (1 / 6 : ℝ) ≤ 8 * t ^ (1 / 6 : ℝ) * Real.log t := by nlinarith
    linarith
  refine htot.trans ?_
  have habs : t ≤ |t| + 2 := by rw [abs_of_pos ht_pos]; linarith
  have h1 : t ^ (1 / 6 : ℝ) ≤ (|t| + 2) ^ (1 / 6 : ℝ) :=
    Real.rpow_le_rpow ht_pos.le habs (by norm_num)
  have h2 : Real.log t ≤ Real.log (|t| + 2) := Real.log_le_log ht_pos habs
  have hpos1 : 0 ≤ t ^ (1 / 6 : ℝ) := by positivity
  have hpos2 : 0 ≤ Real.log t := by linarith
  nlinarith

theorem weyl_subconvexity :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ,
      ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ ≤
        C * (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2) := by
  -- Compactness on [-1000, 1000]
  have hcont : ContinuousOn (fun t : ℝ => ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖)
      (Set.Icc (-1000) 1000) := by
    refine Continuous.continuousOn ?_
    refine continuous_norm.comp ?_
    rw [continuous_iff_continuousAt]
    intro t
    have hne : (1 / 2 : ℂ) + Complex.I * (t : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this
    exact ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt
      (by fun_prop)
  obtain ⟨M0, hM0⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set C : ℝ := max 650 (2 * |M0| + 1)
  refine ⟨C, by positivity, fun t => ?_⟩
  by_cases hhi : 1000 ≤ t
  · have h := weyl_subconvexity_large hhi
    have hC : (650 : ℝ) ≤ C := le_max_left _ _
    have hpos : 0 ≤ (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by linarith [abs_nonneg t]))
    nlinarith
  · by_cases hlo : t ≤ -1000
    · have h := weyl_subconvexity_large (t := -t) (by linarith)
      have hconj : ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ =
          ‖riemannZeta (1 / 2 + Complex.I * ((-t : ℝ) : ℂ))‖ := by
        have hs : (1 / 2 : ℂ) + Complex.I * (t : ℂ) =
            starRingEnd ℂ ((1 / 2 : ℂ) + Complex.I * ((-t : ℝ) : ℂ)) := by
          simp [map_add, map_ofNat, map_mul, Complex.conj_I, Complex.conj_ofReal, map_neg]
        rw [hs, riemannZeta_conj, Complex.norm_conj]
      rw [hconj]
      rw [abs_neg] at h
      have hC : (650 : ℝ) ≤ C := le_max_left _ _
      have hpos : 0 ≤ (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2) :=
        mul_nonneg (by positivity) (Real.log_nonneg (by linarith [abs_nonneg t]))
      nlinarith
    · push Not at hhi hlo
      have hmem : t ∈ Set.Icc (-1000 : ℝ) 1000 := ⟨hlo.le, hhi.le⟩
      have hbd : ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ ≤ |M0| := by
        have := hM0 t hmem
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at this
        exact this.trans (le_abs_self M0)
      have h1 : (1 : ℝ) ≤ (|t| + 2) ^ (1 / 6 : ℝ) :=
        Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
      have h2 : (1 / 2 : ℝ) ≤ Real.log (|t| + 2) := by
        have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        exact hlog2.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
      have hC : 2 * |M0| + 1 ≤ C := le_max_right _ _
      have hprod : (1 / 2 : ℝ) ≤ (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2) := by nlinarith
      nlinarith [abs_nonneg M0]

end WeylSubconvexity

private def LocalCountBound : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ,
    (Complex.zeroCountOn riemannZeta
      {z : ℂ | 1/2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ k+1} : ℝ)
      ≤ A * Real.log (k+3)
-- Local zero count from @ordinarybob’s R1.H2.R1.H1.R1 after @jarrettbranch and @Oceanswave.
section LocalCount
namespace LocalZetaZeroCount

open Complex Real Filter Set Finset MeasureTheory Metric
open scoped Topology

private lemma one_fourth_le_norm_riemannZeta_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta s‖ := by
  have hs1 : 1 < s.re := by linarith
  have hsum_real : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ s.re) := by
    have h := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr hs1)
    exact h.congr fun n ↦ by push_cast; rfl
  have hsum : Summable (fun n : ℕ ↦ (1 : ℂ) / ((n : ℂ) + 1) ^ s) := by
    refine Summable.of_norm (hsum_real.congr fun n ↦ ?_)
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hcast : ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, one_div, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hn]
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs1, hsum.tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_add, Complex.one_cpow, div_one]
  have htail_le : ‖∑' n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ 3 / 4 := by
    have hshift_norm :
        Summable (fun n : ℕ ↦ ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ ‖(1 : ℂ) / ((n : ℂ) + 1) ^ s‖) 1).mpr hsum.norm
    refine (norm_tsum_le_tsum_norm hshift_norm).trans ?_
    rw [hshift_norm.tsum_eq_zero_add]
    have h0 : ‖(1 : ℂ) / (((0 + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ 1 / 4 := by
      have h2 : (((0 + 1 : ℕ) : ℂ) + 1) = ((2 : ℝ) : ℂ) := by norm_num
      rw [h2, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos zero_lt_two,
        show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
      refine inv_anti₀ (by norm_num) ?_
      calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (2 : ℝ) ^ s.re := Real.rpow_le_rpow_of_exponent_le one_le_two hs
    have hshift2 :
        Summable (fun n : ℕ ↦ ‖(1 : ℂ) / (((n + 1 + 1 : ℕ) : ℂ) + 1) ^ s‖) :=
      (summable_nat_add_iff (f := fun n : ℕ ↦ ‖(1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s‖) 1).mpr
        hshift_norm
    have hrest : ∑' n : ℕ, ‖(1 : ℂ) / (((n + 1 + 1 : ℕ) : ℂ) + 1) ^ s‖ ≤ 1 / 2 := by
      have htele2 :
          HasSum (fun n : ℕ ↦ (1 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 3))) (1 / 2) := by
        have h1 : ∀ n : ℕ, (1 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 3)) =
            1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3) := fun n ↦ by
          have ha : (n : ℝ) + 2 ≠ 0 := by positivity
          have hb : (n : ℝ) + 3 ≠ 0 := by positivity
          field_simp; ring
        simp_rw [h1]
        refine (hasSum_iff_tendsto_nat_of_nonneg
          (fun n ↦ by rw [← h1 n]; positivity) (1 / 2)).mpr ?_
        have hpar : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 / ((n : ℝ) + 2) - 1 / ((n : ℝ) + 3)) =
            1 / 2 - 1 / ((N : ℝ) + 2) := by
          intro N
          induction N with
          | zero => simp
          | succ k ih =>
            rw [sum_range_succ, ih, Nat.cast_succ]
            ring
        simp_rw [hpar]
        have hlim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 2)) atTop (𝓝 0) := by
          have h :=
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
          refine h.congr fun N ↦ ?_
          simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
          ring_nf
        simpa using tendsto_const_nhds.sub hlim
      rw [← htele2.tsum_eq]
      refine Summable.tsum_le_tsum (fun n ↦ ?_) hshift2 htele2.summable
      have hn : (0 : ℝ) < (n : ℝ) + 3 := by positivity
      have hcast : (((n + 1 + 1 : ℕ) : ℂ) + 1) = (((n : ℝ) + 3 : ℝ) : ℂ) := by
        push_cast; ring
      rw [hcast, one_div, norm_inv, Complex.norm_cpow_eq_rpow_re_of_pos hn, one_div]
      refine inv_anti₀ (by positivity) ?_
      calc ((n : ℝ) + 2) * ((n : ℝ) + 3) ≤ ((n : ℝ) + 3) ^ (2 : ℝ) := by
              rw [Real.rpow_two, sq]
              nlinarith [Nat.cast_nonneg (α := ℝ) n]
        _ ≤ ((n : ℝ) + 3) ^ s.re :=
              Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hs
    linarith
  have htri :=
    norm_sub_norm_le (1 : ℂ) (-∑' n : ℕ, (1 : ℂ) / (((n + 1 : ℕ) : ℂ) + 1) ^ s)
  rw [sub_neg_eq_add, norm_neg, norm_one] at htri
  linarith

private noncomputable def zetaOne (s : ℂ) : ℂ :=
  s - s * (s - 1) * ∫ t in Set.Ioi (1 : ℝ),
    ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))

private lemma analyticOnNhd_zetaOne : AnalyticOnNhd ℂ zetaOne {s : ℂ | 0 < s.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_lt continuous_const continuous_re)
  exact differentiable_id.differentiableOn.sub
    (((differentiable_id.mul (differentiable_id.sub_const 1)).differentiableOn).mul
      (by simpa only [Nat.cast_one] using RiemannZeta.differentiableOn_sawtooth_integral (N := 1) le_rfl))

private lemma zetaOne_eq {s : ℂ} (hs : 0 < s.re) (hne : s ≠ 1) :
    zetaOne s = (s - 1) * riemannZeta s := by
  rw [RiemannZeta.riemannZeta_eq_sum_add_div_sub_mul_integral (N := 1) le_rfl hs hne]
  simp only [Finset.Icc_self, sum_singleton, Nat.cast_one, Complex.one_cpow, zetaOne]
  have h := sub_ne_zero.mpr hne
  field_simp
  ring

private lemma zetaOne_eq_mul_riemannZeta_of_pos {s : ℂ} (hre : 0 < s.re) (him : 0 < s.im) :
    zetaOne s = (s - 1) * riemannZeta s :=
  zetaOne_eq hre (fun h ↦ by simp [h] at him)

private lemma one_fourth_le_norm_zetaOne_two_add (t : ℝ) :
    (1 / 4 : ℝ) ≤ ‖zetaOne ((2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set c : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
  have hc_re : c.re = 2 := by simp [c]
  rw [zetaOne_eq (by rw [hc_re]; norm_num) (fun h ↦ by simp [h] at hc_re), norm_mul]
  have h1 : (1 : ℝ) ≤ ‖c - 1‖ := by
    have hre : (c - 1).re = 1 := by simp [c]; norm_num
    calc (1 : ℝ) = |(c - 1).re| := by rw [hre, abs_one]
      _ ≤ ‖c - 1‖ := Complex.abs_re_le_norm _
  have h2 : (1 / 4 : ℝ) ≤ ‖riemannZeta c‖ :=
    one_fourth_le_norm_riemannZeta_of_two_le_re (by rw [hc_re])
  nlinarith

private lemma norm_zetaOne_le_of_re_ge {z : ℂ} (hz : (1 / 8 : ℝ) ≤ z.re) :
    ‖zetaOne z‖ ≤ ‖z‖ + 8 * ‖z‖ * ‖z - 1‖ := by
  have hzpos : 0 < z.re := by linarith
  have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(z.re + 1))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have hint :
      ‖∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ ≤ 8 := by
    have h1 :
        ‖∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ ≤
        ∫ t in Set.Ioi (1 : ℝ), ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ :=
      norm_integral_le_integral_norm _
    have h2 :
        ∫ t in Set.Ioi (1 : ℝ), ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ ≤
        ∫ t in Set.Ioi (1 : ℝ), t ^ (-(z.re + 1)) := by
      have hi := RiemannZeta.integrableOn_sawtooth_mul_cpow (N := 1) le_rfl hzpos
      rw [Nat.cast_one] at hi
      refine setIntegral_mono_on hi.norm hdom
        measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
        Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      simp only [neg_re, add_re, one_re]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _)
        (by linarith [Nat.lt_floor_add_one t])
    have h3 : ∫ t in Set.Ioi (1 : ℝ), t ^ (-(z.re + 1)) = 1 / z.re := by
      rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one]
      rw [show -(z.re + 1) + 1 = -z.re by ring, Real.one_rpow, div_neg]
      ring
    have h4 : 1 / z.re ≤ 8 := by
      rw [div_le_iff₀ hzpos]
      linarith
    linarith
  dsimp only [zetaOne]
  calc ‖z - z * (z - 1) * ∫ t in Set.Ioi (1 : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖
      ≤ ‖z‖ + ‖z * (z - 1) * ∫ t in Set.Ioi (1 : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ := norm_sub_le _ _
    _ = ‖z‖ + ‖z‖ * ‖z - 1‖ * ‖∫ t in Set.Ioi (1 : ℝ),
          ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(z + 1))‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ ‖z‖ + ‖z‖ * ‖z - 1‖ * 8 := by gcongr
    _ = ‖z‖ + 8 * ‖z‖ * ‖z - 1‖ := by ring

private lemma divisor_eq_analyticOrderNatAt {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U)
    {z : ℂ} (hz : z ∈ U) : MeromorphicOn.divisor f U z = (analyticOrderNatAt f z : ℤ) := by
  rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hf hz, analyticOrderNatAt]
  cases analyticOrderAt f z with
  | top => simp
  | coe n => simp

private lemma zeroCountOn_le_of_jensen {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R)) (hfc : f c ≠ 0)
    (hb : ∀ z ∈ sphere c R, ‖f z‖ ≤ M) {S : Set ℂ} (hS : S ⊆ closedBall c r) :
    (zeroCountOn f S : ℝ) ≤ Real.log (M / ‖f c‖) / Real.log (R / r) := by
  have hR : 0 < R := hr.trans hrR
  have hf' : AnalyticOnNhd ℂ f (closedBall c |R|) := by rwa [abs_of_pos hR]
  have hJ := AnalyticOnNhd.sum_divisor_le (r := r) (R := R) (M := M)
    (by rwa [abs_of_pos hr]) (by rwa [abs_of_pos hr, abs_of_pos hR]) hM hf' hfc
    (by rwa [abs_of_pos hR])
  rw [abs_of_pos hr] at hJ
  set D := MeromorphicOn.divisor f (closedBall c r)
  have hfr : AnalyticOnNhd ℂ f (closedBall c r) := hf.mono (closedBall_subset_closedBall hrR.le)
  have hDfin : (Function.support D).Finite := D.finiteSupport (isCompact_closedBall c r)
  set F := hDfin.toFinset
  set g : ℂ → ℕ := fun s ↦ analyticOrderNatAt f s
  have hsub : S ∩ Function.support g ⊆ (F : Set ℂ) := by
    intro s ⟨hsS, hs⟩
    simp only [Set.Finite.coe_toFinset, Function.mem_support, F]
    rw [divisor_eq_analyticOrderNatAt hfr (hS hsS)]
    exact_mod_cast hs
  have hfin : (S ∩ Function.support g).Finite := F.finite_toSet.subset hsub
  have h1 : zeroCountOn f S ≤ ∑ s ∈ F, g s := by
    unfold zeroCountOn
    rw [finsum_mem_eq_sum g hfin]
    exact sum_le_sum_of_subset fun x hx ↦ hsub (by simpa using hx)
  have h2 : (∑ᶠ u, D u) = ∑ u ∈ F, (g u : ℤ) := by
    rw [finsum_eq_sum_of_support_subset D (s := F) (by simp [F])]
    refine sum_congr rfl fun u hu ↦ ?_
    have huD : u ∈ Function.support D := by simpa [F] using hu
    exact divisor_eq_analyticOrderNatAt hfr (D.supportWithinDomain huD)
  have h3 : ((∑ᶠ u, D u : ℤ) : ℝ) = ((∑ s ∈ F, g s : ℕ) : ℝ) := by
    rw [h2]; push_cast; rfl
  calc (zeroCountOn f S : ℝ) ≤ ((∑ s ∈ F, g s : ℕ) : ℝ) := by exact_mod_cast h1
    _ = ((∑ᶠ u, D u : ℤ) : ℝ) := h3.symm
    _ ≤ _ := hJ

private lemma zeroCountOn_riemannZeta_eq_zetaOne {S : Set ℂ}
    (hS : ∀ z ∈ S, 0 < z.re ∧ 0 < z.im) :
    zeroCountOn riemannZeta S = zeroCountOn zetaOne S := by
  unfold zeroCountOn
  refine finsum_congr fun z ↦ ?_
  by_cases hz : z ∈ S
  · simp only [hz, finsum_true]
    have hpos := hS z hz
    set Q : Set ℂ := {w : ℂ | 0 < w.re} ∩ {w : ℂ | 0 < w.im}
    have hQ_open : IsOpen Q :=
      (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_const continuous_im)
    have hev : zetaOne =ᶠ[𝓝 z] fun w : ℂ ↦ (w - 1) * riemannZeta w := by
      filter_upwards [hQ_open.mem_nhds hpos] with w hw
      exact zetaOne_eq_mul_riemannZeta_of_pos hw.1 hw.2
    have hord_eq : analyticOrderAt zetaOne z =
        analyticOrderAt (fun w : ℂ ↦ (w - 1) * riemannZeta w) z :=
      analyticOrderAt_congr hev
    have hz1 : z ≠ 1 := fun h ↦ by
      have him0 : z.im = 0 := by rw [h]; simp
      linarith [hpos.2]
    have han_sub : AnalyticAt ℂ (fun w : ℂ ↦ w - 1) z :=
      analyticAt_id.sub analyticAt_const
    have han_zeta : AnalyticAt ℂ riemannZeta z := by
      have hd : DifferentiableOn ℂ riemannZeta ({1}ᶜ : Set ℂ) :=
        fun w hw ↦ (differentiableAt_riemannZeta hw).differentiableWithinAt
      exact (hd.analyticOnNhd isOpen_compl_singleton) z hz1
    have hsub_ord : analyticOrderAt (fun w : ℂ ↦ w - 1) z = 0 :=
      han_sub.analyticOrderAt_eq_zero.mpr (sub_ne_zero.mpr hz1)
    have hmul : analyticOrderAt (fun w : ℂ ↦ (w - 1) * riemannZeta w) z =
        analyticOrderAt riemannZeta z := by
      change analyticOrderAt ((fun w : ℂ ↦ w - 1) * riemannZeta) z = _
      rw [analyticOrderAt_mul han_sub han_zeta, hsub_ord, zero_add]
    simp only [analyticOrderNatAt, hord_eq, hmul]
  · simp [hz]

end LocalZetaZeroCount

open Complex Real Metric LocalZetaZeroCount in
theorem local_count : LocalCountBound := by
  refine ⟨7 / Real.log ((15 / 8 : ℝ) / (7 / 4)), ?_, fun k ↦ ?_⟩
  · have hlog : 0 < Real.log ((15 / 8 : ℝ) / (7 / 4)) := Real.log_pos (by norm_num)
    positivity
  · set S : Set ℂ := {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ (k : ℝ) + 1}
    set t : ℝ := (k : ℝ) + 1 / 2
    set c : ℂ := (2 : ℂ) + (t : ℂ) * Complex.I
    set M : ℝ := 50 * ((k : ℝ) + 3) ^ 2
    have hS_pos : ∀ z ∈ S, 0 < z.re ∧ 0 < z.im := fun z hz ↦
      ⟨by linarith [hz.1], lt_of_le_of_lt (Nat.cast_nonneg k) hz.2.2.1⟩
    have hS_ball : S ⊆ closedBall c (7 / 4) := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm]
      have hre : (z - c).re = z.re - 2 := by simp [c]
      have him : (z - c).im = z.im - t := by simp [c]
      have hsq : ‖z - c‖ ^ 2 ≤ (7 / 4 : ℝ) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him]
        have hre_le : (z.re - 2) * (z.re - 2) ≤ (3 / 2 : ℝ) * (3 / 2) := by
          nlinarith [hz.1, hz.2.1]
        have him_le : (z.im - t) * (z.im - t) ≤ (1 / 2 : ℝ) * (1 / 2) := by
          dsimp only [t]
          nlinarith [hz.2.2.1, hz.2.2.2]
        nlinarith
      nlinarith [norm_nonneg (z - c)]
    have hball_re : ∀ z ∈ closedBall c (15 / 8), (1 / 8 : ℝ) ≤ z.re := by
      intro z hz
      rw [mem_closedBall, dist_eq_norm] at hz
      have hre : |z.re - 2| ≤ 15 / 8 := by
        have h := Complex.abs_re_le_norm (z - c)
        simpa [c] using h.trans hz
      linarith [(abs_le.mp hre).1]
    have han : AnalyticOnNhd ℂ zetaOne (closedBall c (15 / 8)) :=
      analyticOnNhd_zetaOne.mono fun z hz ↦ by
        show 0 < z.re
        linarith [hball_re z hz]
    have hc_ge : (1 / 4 : ℝ) ≤ ‖zetaOne c‖ := one_fourth_le_norm_zetaOne_two_add t
    have hc_ne : zetaOne c ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hc_ge; norm_num at hc_ge
    have hM1 : 1 ≤ M := by
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      dsimp only [M]
      nlinarith
    have hMb : ∀ z ∈ sphere c (15 / 8), ‖zetaOne z‖ ≤ M := by
      intro z hz
      have hz_cl : z ∈ closedBall c (15 / 8) := sphere_subset_closedBall hz
      have hdist : ‖z - c‖ = 15 / 8 := by simpa [mem_sphere, dist_eq_norm] using hz
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hc_norm : ‖c‖ ≤ (k : ℝ) + 5 / 2 := by
        have h := Complex.norm_le_abs_re_add_abs_im c
        have hre : c.re = 2 := by simp [c]
        have him : c.im = t := by simp [c]
        rw [hre, him, abs_of_nonneg (by norm_num), abs_of_nonneg (by positivity)] at h
        dsimp only [t] at h
        linarith
      have hz_norm : ‖z‖ ≤ 2 * ((k : ℝ) + 3) := by
        have htri : ‖z‖ ≤ ‖c‖ + ‖z - c‖ := by
          simpa [add_sub_cancel] using norm_add_le c (z - c)
        linarith
      have hz1_norm : ‖z - 1‖ ≤ 3 * ((k : ℝ) + 3) := by
        have htri : ‖z - 1‖ ≤ ‖z‖ + 1 := by
          simpa using norm_sub_le z (1 : ℂ)
        linarith
      have hbd := norm_zetaOne_le_of_re_ge (hball_re z hz_cl)
      have hprod : 8 * ‖z‖ * ‖z - 1‖ ≤ 8 * (2 * ((k : ℝ) + 3)) * (3 * ((k : ℝ) + 3)) := by
        have h1 : 0 ≤ 8 * ‖z‖ := by positivity
        have h2 : 0 ≤ ‖z - 1‖ := norm_nonneg _
        nlinarith
      dsimp only [M]
      nlinarith
    have hJ := zeroCountOn_le_of_jensen (f := zetaOne) (c := c) (r := 7 / 4) (R := 15 / 8)
      (M := M) (by norm_num) (by norm_num) hM1 han hc_ne hMb hS_ball
    rw [← zeroCountOn_riemannZeta_eq_zetaOne hS_pos] at hJ
    have hlog_bd : Real.log (M / ‖zetaOne c‖) ≤ 7 * Real.log ((k : ℝ) + 3) := by
      have hk3 : (3 : ℝ) ≤ (k : ℝ) + 3 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hdiv_pos : 0 < M / ‖zetaOne c‖ := div_pos (by linarith) (by linarith)
      have hratio : M / ‖zetaOne c‖ ≤ ((k : ℝ) + 3) ^ (7 : ℕ) := by
        have h1 : M / ‖zetaOne c‖ ≤ 4 * M := by
          rw [div_le_iff₀ (by linarith)]
          nlinarith
        have h2 : (200 : ℝ) ≤ ((k : ℝ) + 3) ^ (5 : ℕ) := by
          calc (200 : ℝ) ≤ (3 : ℝ) ^ (5 : ℕ) := by norm_num
            _ ≤ ((k : ℝ) + 3) ^ (5 : ℕ) := by gcongr
        have h3 : 4 * M = 200 * ((k : ℝ) + 3) ^ (2 : ℕ) := by dsimp only [M]; ring
        have h4 : ((k : ℝ) + 3) ^ (5 : ℕ) * ((k : ℝ) + 3) ^ (2 : ℕ) =
            ((k : ℝ) + 3) ^ (7 : ℕ) := by ring
        nlinarith [sq_nonneg ((k : ℝ) + 3)]
      calc Real.log (M / ‖zetaOne c‖) ≤ Real.log (((k : ℝ) + 3) ^ (7 : ℕ)) :=
            Real.log_le_log hdiv_pos hratio
        _ = 7 * Real.log ((k : ℝ) + 3) := by rw [Real.log_pow]; norm_num
    have hlog_pos : 0 < Real.log ((15 / 8 : ℝ) / (7 / 4)) := Real.log_pos (by norm_num)
    calc (zeroCountOn riemannZeta S : ℝ)
        ≤ Real.log (M / ‖zetaOne c‖) / Real.log ((15 / 8 : ℝ) / (7 / 4)) := hJ
      _ ≤ (7 * Real.log ((k : ℝ) + 3)) / Real.log ((15 / 8 : ℝ) / (7 / 4)) := by gcongr
      _ = 7 / Real.log ((15 / 8 : ℝ) / (7 / 4)) * Real.log ((k : ℝ) + 3) := by ring
end LocalCount

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H3_R1.H1 := by
  refine ⟨local_count, fourth_moment, ?_⟩
  intro ε hε
  obtain ⟨C, hC, hW⟩ := WeylSubconvexity.weyl_subconvexity
  let a : ℝ := 1 / 6 + ε
  have ha : 0 < a := by unfold a; positivity
  refine ⟨C / ε * 2 ^ a, by positivity, ?_⟩
  intro t ht
  have ht0 : 0 < t := by linarith
  have h := hW t
  rw [abs_of_pos ht0] at h
  apply h.trans
  calc
    _ ≤ C * (t + 2) ^ (1 / 6 : ℝ) * ((t + 2) ^ ε / ε) :=
      mul_le_mul_of_nonneg_left (Real.log_le_rpow_div (by positivity) hε) (by positivity)
    _ = C / ε * (t + 2) ^ a := by
      unfold a
      rw [Real.rpow_add (by positivity : 0 < t + 2)]
      ring
    _ ≤ C / ε * (2 * t) ^ a :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) (by linarith) ha.le) (by positivity)
    _ = C / ε * 2 ^ a * t ^ a := by
      rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) ht0.le, mul_assoc]

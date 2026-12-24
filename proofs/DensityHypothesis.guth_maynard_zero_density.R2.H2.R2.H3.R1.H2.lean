import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H3_R1
import Mathlib

/-
Huxley's large-values estimate for divisor-bounded coefficients, 23/30 ≤ σ ≤ 1.
Credit: @wholien. Sources from lefttosolve2/open-math-agents (Apache-2.0):
* @ordinarybob's R1.H2.R1.H1.R1.H2 (Huxley), with credits below;
* @Stewasev's R1.H3.R1.H4.R1.H3 (divisor bound);
* @jarrettbranch's reduction R1.H3.R1.H4.R1 (power expansion, Taylor
  approximation and fibre counting), adapted to half-open blocks.

Choose k minimal with N^k ≥ T^(1/(3σ-1)). Huxley's second term is then
small enough. For k ≥ 3 minimality also controls the first term; for
k ≤ 2 use the extra N^(4(1-σ)) allowance in this reduction.
-/
-- Detection and Gaussian kernel from @ordinarybob’s R1.H2.R1.H1.R1, after @jarrettbranch and @Oceanswave.
private def DetStmt : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∃ C T₀ : ℝ, 0 < C ∧ ∀ X Y : ℝ, T₀ ≤ X → X ≤ Y →
    ∃ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ C * (ArithmeticFunction.sigma 0 n : ℝ)) ∧
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 + η ≤ ρ.re → X ≤ ρ.im → Y ≤ ρ.im ^ 2 →
      1 ≤ ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y ^ (1 + η)⌋₊, c n * (n : ℂ) ^ (-ρ)‖ +
        C * Y ^ (1 / 2 - ρ.re) *
          ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
            ‖riemannZeta (1 / 2 + Complex.I * t) *
              ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
                ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖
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
noncomputable section
open Finset Interval MeasureTheory Complex Topology Filter Set Asymptotics Real
namespace H3Proof

open Real MeasureTheory Complex Filter Topology Set

theorem gauss_line (c L : ℝ) :
    ∫ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) =
      (Real.sqrt π : ℂ) * Complex.exp (-(L : ℂ) ^ 2 / 4) := by
  have key : ∀ v : ℝ, ((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L =
      (-1 : ℂ) * (v : ℂ) ^ 2 + (I * (2 * c - L)) * v + (c ^ 2 - c * L) := by
    intro v
    ring_nf
    rw [I_sq]
    ring
  simp_rw [key]
  rw [integral_cexp_quadratic (by norm_num : ((-1 : ℂ)).re < 0)]
  have h1 : ((π : ℂ) / -(-1 : ℂ)) ^ (1 / 2 : ℂ) = (Real.sqrt π : ℂ) := by
    rw [neg_neg, div_one, Real.sqrt_eq_rpow, Complex.ofReal_cpow (le_of_lt Real.pi_pos)]
    norm_num
  rw [h1]
  congr 1
  congr 1
  ring_nf
  rw [I_sq]
  ring

theorem inv_eq_laplace {w : ℂ} (hw : 0 < w.re) :
    ∫ u : ℝ in Set.Ioi 0, Complex.exp (-w * u) = 1 / w := by
  have h := integral_exp_mul_complex_Ioi (a := -w) (by simp; linarith) 0
  have hw0 : w ≠ 0 := by intro h0; rw [h0] at hw; simp at hw
  rw [h]
  simp

theorem norm_integrand (c v L u : ℝ) :
    ‖Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * ((L + u : ℝ) : ℂ))‖ =
      Real.exp (c ^ 2 - c * L) * Real.exp (-v ^ 2) * Real.exp (-c * u) := by
  rw [Complex.norm_exp, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp [sq, Complex.mul_re, Complex.add_re, Complex.sub_re]
  ring

theorem integrable_prod_integrand {c : ℝ} (hc : 0 < c) (L : ℝ) :
    Integrable (fun p : ℝ × ℝ => Complex.exp (((c : ℂ) + p.1 * I) ^ 2 -
      ((c : ℂ) + p.1 * I) * ((L + p.2 : ℝ) : ℂ))) (volume.prod (volume.restrict (Set.Ioi 0))) := by
  have hf : Integrable (fun v : ℝ => (Real.exp (c ^ 2 - c * L) * Real.exp (-v ^ 2) : ℝ)) volume := by
    have := (integrable_exp_neg_mul_sq (b := 1) one_pos).const_mul (Real.exp (c ^ 2 - c * L))
    simpa using this
  have hg : Integrable (fun u : ℝ => Real.exp (-c * u)) (volume.restrict (Set.Ioi 0)) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hprod := hf.mul_prod hg
  refine hprod.mono' ?_ ?_
  · refine (Continuous.aestronglyMeasurable ?_)
    fun_prop
  · refine Filter.Eventually.of_forall (fun p => ?_)
    rw [norm_integrand]

theorem mellin_pos {c : ℝ} (hc : 0 < c) (L : ℝ) :
    ∫ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) / ((c : ℂ) + v * I) =
      (Real.sqrt π : ℂ) * ∫ u : ℝ in Set.Ioi 0, Complex.exp (-((L + u : ℝ) : ℂ) ^ 2 / 4) := by
  have step1 : ∀ v : ℝ, Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * L) /
      ((c : ℂ) + v * I) = ∫ u : ℝ in Set.Ioi 0,
        Complex.exp (((c : ℂ) + v * I) ^ 2 - ((c : ℂ) + v * I) * ((L + u : ℝ) : ℂ)) := by
    intro v
    have hre : 0 < ((c : ℂ) + v * I).re := by simp; exact hc
    rw [div_eq_mul_one_div, ← inv_eq_laplace hre, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
    simp only
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  simp_rw [step1]
  rw [integral_integral_swap (integrable_prod_integrand hc L)]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall (fun u => ?_))
  simp only
  rw [gauss_line c (L + u)]

private noncomputable def Vfun (y : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt π)) * ∫ u in Set.Ioi 0, Real.exp (-(Real.log y + u) ^ 2 / 4)

private noncomputable def phi (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 4) / (2 * Real.sqrt Real.pi)

lemma sqrt_pi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos

lemma phi_nonneg (x : ℝ) : 0 ≤ phi x := by
  have := sqrt_pi_pos
  unfold phi; positivity

lemma integrable_gauss4 : Integrable (fun x : ℝ => Real.exp (-x ^ 2 / 4)) := by
  have h := integrable_exp_neg_mul_sq (b := (1/4 : ℝ)) (by norm_num)
  exact h.congr (Eventually.of_forall fun x => congrArg Real.exp (by ring))

lemma integral_gauss4 : ∫ x : ℝ, Real.exp (-x ^ 2 / 4) = 2 * Real.sqrt Real.pi := by
  have h := integral_gaussian (1/4 : ℝ)
  have h1 : (fun x : ℝ => Real.exp (-x ^ 2 / 4)) = fun x => Real.exp (-(1/4) * x ^ 2) := by
    funext x; congr 1; ring
  rw [h1, h, show Real.pi / (1/4) = 2 ^ 2 * Real.pi by ring, Real.sqrt_mul (by norm_num),
    Real.sqrt_sq (by norm_num)]

lemma integrable_phi : Integrable phi := by
  unfold phi; exact integrable_gauss4.div_const _

lemma integral_phi : ∫ x, phi x = 1 := by
  have := sqrt_pi_pos
  unfold phi; rw [integral_div, integral_gauss4]; field_simp

lemma integral_Ioi_shift (g : ℝ → ℝ) (s : ℝ) :
    ∫ u in Set.Ioi (0:ℝ), g (s + u) = ∫ x in Set.Ioi s, g x := by
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) (fun x => (Set.Ioi s).indicator g x) s]
  congr 1; funext u
  by_cases hu : 0 < u
  · rw [Set.indicator_of_mem (show u ∈ Set.Ioi (0:ℝ) from hu),
      Set.indicator_of_mem (show u + s ∈ Set.Ioi s by simp [hu]), add_comm]
  · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0:ℝ) from hu),
      Set.indicator_of_notMem (show u + s ∉ Set.Ioi s by simpa using hu)]

lemma V_eq (y : ℝ) : Vfun y = ∫ x in Set.Ioi (Real.log y), phi x := by
  unfold Vfun phi
  have h := integral_Ioi_shift (fun x => Real.exp (-x ^ 2 / 4)) (Real.log y)
  rw [integral_div, h]
  ring

lemma V_nonneg (y : ℝ) : 0 ≤ Vfun y := by
  rw [V_eq]; exact setIntegral_nonneg measurableSet_Ioi (fun x _ => phi_nonneg x)

lemma V_le_one (y : ℝ) : Vfun y ≤ 1 := by
  rw [V_eq, ← integral_phi]
  exact setIntegral_le_integral integrable_phi (Eventually.of_forall phi_nonneg)

lemma V_le_exp {y : ℝ} (hy : 1 ≤ y) : Vfun y ≤ Real.exp (-(Real.log y) ^ 2 / 4) := by
  unfold Vfun
  have hA0 : 0 ≤ Real.log y := Real.log_nonneg hy
  have hmono : ∫ u in Set.Ioi (0:ℝ), Real.exp (-(Real.log y + u) ^ 2 / 4) ≤
      ∫ u in Set.Ioi (0:ℝ), Real.exp (-(Real.log y) ^ 2 / 4) * Real.exp (-u ^ 2 / 4) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun u => (Real.exp_pos _).le)
      (integrable_gauss4.integrableOn.const_mul _) ?_
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun u hu => ?_)
    show Real.exp _ ≤ Real.exp _ * Real.exp _
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have hu' : 0 < u := hu
    nlinarith [mul_nonneg hA0 hu'.le]
  have hI : ∫ u in Set.Ioi (0:ℝ), Real.exp (-u ^ 2 / 4) ≤ 2 * Real.sqrt Real.pi := by
    rw [← integral_gauss4]
    exact setIntegral_le_integral integrable_gauss4
      (Eventually.of_forall fun u => (Real.exp_pos _).le)
  rw [integral_const_mul] at hmono
  have hpos := sqrt_pi_pos
  calc 1 / (2 * Real.sqrt Real.pi) * ∫ u in Set.Ioi (0:ℝ), Real.exp (-(Real.log y + u) ^ 2 / 4)
      ≤ 1 / (2 * Real.sqrt Real.pi) *
          (Real.exp (-(Real.log y) ^ 2 / 4) * (2 * Real.sqrt Real.pi)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hmono.trans (mul_le_mul_of_nonneg_left hI (Real.exp_pos _).le)
    _ = Real.exp (-(Real.log y) ^ 2 / 4) := by field_simp

lemma V_inv {Y : ℝ} (_hY : 0 < Y) : Vfun (1 / Y) = 1 - Vfun Y := by
  rw [V_eq, V_eq, one_div, Real.log_inv, ← integral_phi]
  have hi := integrable_phi
  have h1 := intervalIntegral.integral_Iic_add_Ioi (b := -Real.log Y) hi.integrableOn hi.integrableOn
  have h2 : ∫ x in Set.Iic (-Real.log Y), phi x = ∫ x in Set.Ioi (Real.log Y), phi x := by
    rw [← integral_comp_neg_Ioi]
    congr 1; funext x; unfold phi; ring_nf
  linarith

theorem strip_identity (f : ℂ → ℂ) (xl xr p a b : ℝ) (hb : b < p) (ha : p < a)
    (hdiff : ∀ w : ℂ, w.im ≠ p → DifferentiableAt ℂ f w)
    (hR : Integrable (fun v : ℝ => f (xr + v * I)))
    (hL : Integrable (fun v : ℝ => f (xl + v * I)))
    (htop : Tendsto (fun T : ℝ => ∫ x in xl..xr, f (x + T * I)) atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ => ∫ x in xl..xr, f (x + T * I)) atBot (𝓝 0)) :
    I * ((∫ v : ℝ, f (xr + v * I)) - ∫ v : ℝ, f (xl + v * I)) =
      (∫ x in xl..xr, f (x + b * I)) - (∫ x in xl..xr, f (x + a * I)) +
        I * ∫ y in b..a, (f (xr + y * I) - f (xl + y * I)) := by
  obtain ⟨D, hD⟩ : ∃ D : ℝ → ℂ, D = fun y : ℝ => f (xr + y * I) - f (xl + y * I) := ⟨_, rfl⟩
  have hDi : Integrable D := by rw [hD]; exact hR.sub hL
  have hrect : ∀ y0 y1 : ℝ, y0 ≤ y1 → (y1 < p ∨ p < y0) →
      I * ∫ y in y0..y1, D y =
        (∫ x in xl..xr, f (x + y1 * I)) - ∫ x in xl..xr, f (x + y0 * I) := by
    intro y0 y1 hy hp
    have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨xl, y0⟩ ⟨xr, y1⟩
      (by
        intro w hw
        have h2 : w.im ∈ Set.uIcc y0 y1 := hw.2
        rw [Set.uIcc_of_le hy] at h2
        apply (hdiff w _).differentiableWithinAt
        rcases hp with hp | hp
        · exact ne_of_lt (by linarith [h2.2])
        · exact ne_of_gt (by linarith [h2.1]))
    dsimp only at hC
    have hR' : IntervalIntegrable (fun y : ℝ => f (xr + y * I)) volume y0 y1 :=
      hR.intervalIntegrable
    have hL' : IntervalIntegrable (fun y : ℝ => f (xl + y * I)) volume y0 y1 :=
      hL.intervalIntegrable
    rw [hD, intervalIntegral.integral_sub hR' hL']
    rw [smul_eq_mul, smul_eq_mul] at hC
    linear_combination hC
  have hup : I * ∫ y in Set.Ioi a, D y = -(∫ x in xl..xr, f (x + a * I)) := by
    have h1 : Tendsto (fun T : ℝ => I * ∫ y in a..T, D y) atTop
        (𝓝 (I * ∫ y in Set.Ioi a, D y)) :=
      (intervalIntegral_tendsto_integral_Ioi a hDi.integrableOn tendsto_id).const_mul I
    have h2 : Tendsto (fun T : ℝ => I * ∫ y in a..T, D y) atTop
        (𝓝 (0 - ∫ x in xl..xr, f (x + a * I))) := by
      refine (htop.sub_const _).congr' ?_
      filter_upwards [eventually_ge_atTop a] with T hT
      exact (hrect a T hT (Or.inr ha)).symm
    rw [tendsto_nhds_unique h1 h2, zero_sub]
  have hdown : I * ∫ y in Set.Iic b, D y = ∫ x in xl..xr, f (x + b * I) := by
    have h1 : Tendsto (fun T : ℝ => I * ∫ y in T..b, D y) atBot
        (𝓝 (I * ∫ y in Set.Iic b, D y)) :=
      (intervalIntegral_tendsto_integral_Iic b hDi.integrableOn tendsto_id).const_mul I
    have h2 : Tendsto (fun T : ℝ => I * ∫ y in T..b, D y) atBot
        (𝓝 ((∫ x in xl..xr, f (x + b * I)) - 0)) := by
      refine (hbot.const_sub _).congr' ?_
      filter_upwards [eventually_le_atBot b] with T hT
      exact (hrect T b hT (Or.inl hb)).symm
    rw [tendsto_nhds_unique h1 h2, sub_zero]
  have hsplit : ∫ v : ℝ, D v =
      (∫ y in Set.Iic b, D y) + (∫ y in b..a, D y) + ∫ y in Set.Ioi a, D y := by
    rw [← intervalIntegral.integral_Iic_add_Ioi hDi.integrableOn hDi.integrableOn (b := a),
      ← intervalIntegral.integral_Iic_sub_Iic hDi.integrableOn hDi.integrableOn (a := b) (b := a)]
    ring
  have hsub : (∫ v : ℝ, f (xr + v * I)) - ∫ v : ℝ, f (xl + v * I) = ∫ v : ℝ, D v := by
    rw [hD]; exact (integral_sub hR hL).symm
  have hmid : (∫ y in b..a, (f (xr + y * I) - f (xl + y * I))) = ∫ y in b..a, D y := by
    rw [hD]
  rw [hsub, hsplit, hmid, mul_add, mul_add, hup, hdown]
  ring

lemma norm_cexp_sq (w : ℂ) : ‖Complex.exp (w ^ 2)‖ = Real.exp (w.re ^ 2 - w.im ^ 2) := by
  rw [Complex.norm_exp]
  congr 1
  simp [sq]

lemma integrable_pg {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : ℝ => (1 + |v|) * Real.exp (-b * v ^ 2)) := by
  have h0 : Integrable (fun v : ℝ => Real.exp (-b * v ^ 2)) := integrable_exp_neg_mul_sq hb
  have h1 : Integrable (fun v : ℝ => v * Real.exp (-b * v ^ 2)) := integrable_mul_exp_neg_mul_sq hb
  refine (h0.add h1.norm).congr (Eventually.of_forall fun v => ?_)
  simp only [Pi.add_apply, norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  ring

lemma integrable_pg1 : Integrable (fun v : ℝ => (1 + |v|) * Real.exp (-v ^ 2)) := by
  have := integrable_pg (b := 1) one_pos
  simpa using this

lemma tendsto_poly_gauss (n : ℕ) :
    Tendsto (fun y : ℝ => (1 + y) ^ n * Real.exp (-y ^ 2)) atTop (𝓝 0) := by
  have h := (tendsto_pow_mul_exp_neg_atTop_nhds_zero n).const_mul (2 ^ n)
  rw [mul_zero] at h
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with y hy
    positivity
  · filter_upwards [eventually_ge_atTop (1:ℝ)] with y hy
    calc (1 + y) ^ n * Real.exp (-y ^ 2) ≤ (2 * y) ^ n * Real.exp (-y) := by
          gcongr
          · linarith
          · nlinarith
      _ = 2 ^ n * (y ^ n * Real.exp (-y)) := by ring

lemma tendsto_pg_abs (l : Filter ℝ) (hl : Tendsto (fun T : ℝ => |T|) l atTop) :
    Tendsto (fun T : ℝ => (1 + |T|) * Real.exp (-T ^ 2)) l (𝓝 0) := by
  have h := (tendsto_poly_gauss 1).comp hl
  refine h.congr (fun T => ?_)
  simp [sq_abs]

lemma cont_line {f : ℂ → ℂ} {c : ℝ} (h : ∀ v : ℝ, DifferentiableAt ℂ f (c + v * I)) :
    Continuous (fun v : ℝ => f (c + v * I)) :=
  continuous_iff_continuousAt.2 fun v =>
    ContinuousAt.comp (g := f) (h v).continuousAt (by fun_prop)

lemma zeta_bd {s : ℂ} (h1 : 1/2 ≤ s.re) (h2 : s.re ≤ 5/2) (h3 : 1/2 ≤ ‖1 - s‖) :
    ‖riemannZeta s‖ ≤ 8 * (1 + |s.im|) := by
  have hs1 : s ≠ 1 := by intro h; rw [h, sub_self, norm_zero] at h3; linarith
  have h := RiemannZeta.norm_riemannZeta_sub_sum_le (N := 1) le_rfl (by linarith) hs1
  simp only [Nat.cast_one, Real.one_rpow, Finset.Icc_self, sum_singleton,
    Complex.one_cpow, mul_one, norm_sub_rev s 1] at h
  have ht := norm_le_norm_sub_add (riemannZeta s) 1
  rw [norm_one] at ht
  have ha : 1 / ‖1 - s‖ ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hb : ‖s‖ / s.re ≤ 2 * ‖s‖ := by
    rw [div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg s]
  have hc : ‖s‖ ≤ s.re + |s.im| := by
    have := Complex.norm_le_abs_re_add_abs_im s; rwa [abs_of_pos (by linarith)] at this
  nlinarith [abs_nonneg s.im]

end H3Proof

namespace H3Proof

open Real MeasureTheory Complex Filter Topology Set

private noncomputable def Mx (N : ℕ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-s)

lemma Mx_differentiable (N : ℕ) : Differentiable ℂ (Mx N) := by
  intro s
  unfold Mx
  apply DifferentiableAt.fun_sum
  intro n hn
  have hn0 : (n : ℂ) ≠ 0 := by
    have : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    exact_mod_cast (by omega : n ≠ 0)
  exact (differentiableAt_const _).mul ((differentiableAt_id.neg).const_cpow (Or.inl hn0))

lemma norm_Mx_le (N : ℕ) {s : ℂ} (hs : 0 ≤ s.re) : ‖Mx N s‖ ≤ N := by
  unfold Mx
  calc _ ≤ ∑ n ∈ Finset.Icc 1 N, ‖((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-s)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ n ∈ Finset.Icc 1 N, (1:ℝ) := by
        apply sum_le_sum; intro n hn
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        rw [norm_mul, Complex.norm_natCast_cpow_of_pos (by omega)]
        have h1 : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
        have h2 : (n:ℝ) ^ (-s).re ≤ 1 := by
          apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1)
          simp only [Complex.neg_re]; linarith
        calc _ ≤ 1 * 1 := mul_le_mul h1 h2 (by positivity) zero_le_one
          _ = 1 := by ring
    _ = N := by simp

private noncomputable def gfun (N : ℕ) (ρ : ℂ) (Y : ℝ) (w : ℂ) : ℂ :=
  riemannZeta (ρ + w) * Mx N (ρ + w) * (Y : ℂ) ^ w

private noncomputable def Hfun (N : ℕ) (ρ : ℂ) (Y : ℝ) (w : ℂ) : ℂ :=
  dslope (gfun N ρ Y) 0 w * Complex.exp (w ^ 2)

lemma H_eq {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) {w : ℂ} (hw : w ≠ 0) :
    Hfun N ρ Y w =
      riemannZeta (ρ + w) * Mx N (ρ + w) * (Y : ℂ) ^ w * Complex.exp (w ^ 2) / w := by
  unfold Hfun
  rw [dslope_of_ne _ hw, slope_def_field]
  simp only [gfun, add_zero, hρ, zero_mul, sub_zero]
  ring

lemma norm_H {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 0 < Y) {w : ℂ}
    (hw : w ≠ 0) :
    ‖Hfun N ρ Y w‖ = ‖riemannZeta (ρ + w)‖ * ‖Mx N (ρ + w)‖ * Y ^ w.re *
      Real.exp (w.re ^ 2 - w.im ^ 2) / ‖w‖ := by
  rw [H_eq hρ hw, norm_div, norm_mul, norm_mul, norm_mul,
    Complex.norm_cpow_eq_rpow_re_of_pos hY, norm_cexp_sq]

lemma g_diffAt (N : ℕ) (ρ : ℂ) {Y : ℝ} (hY : 0 < Y) {w : ℂ} (hw : ρ + w ≠ 1) :
    DifferentiableAt ℂ (gfun N ρ Y) w := by
  have hY' : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have h1 : DifferentiableAt ℂ (fun w => riemannZeta (ρ + w)) w :=
    (differentiableAt_riemannZeta hw).comp w ((differentiableAt_const ρ).add differentiableAt_id)
  have h2 : DifferentiableAt ℂ (fun w => Mx N (ρ + w)) w :=
    (Mx_differentiable N _).comp w ((differentiableAt_const ρ).add differentiableAt_id)
  exact (h1.mul h2).mul (differentiableAt_id.const_cpow (Or.inl hY'))

lemma H_diffAt (N : ℕ) {ρ : ℂ} {Y : ℝ} (hY : 0 < Y) (hρ1 : ρ ≠ 1) {w : ℂ} (hw : ρ + w ≠ 1) :
    DifferentiableAt ℂ (Hfun N ρ Y) w := by
  have hU : IsOpen {w : ℂ | ρ + w ≠ 1} := isOpen_ne_fun (by fun_prop) (by fun_prop)
  have h0 : (0 : ℂ) ∈ {w : ℂ | ρ + w ≠ 1} := by simpa using hρ1
  have hg : DifferentiableOn ℂ (gfun N ρ Y) {w : ℂ | ρ + w ≠ 1} :=
    fun w hw => (g_diffAt N ρ hY hw).differentiableWithinAt
  have hd := (differentiableOn_dslope (hU.mem_nhds h0)).2 hg
  have h1 := (hd w hw).differentiableAt (hU.mem_nhds hw)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => Complex.exp (w ^ 2)) w := by fun_prop
  exact h1.mul h2

lemma line_bound {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 0 < Y) (hγ : 0 ≤ ρ.im)
    {x : ℝ} (hx : ρ.re + x = 1/2 ∨ ρ.re + x = 5/2) (hx0 : x ≠ 0) (v : ℝ) :
    ‖Hfun N ρ Y (x + v * I)‖ ≤
      (8 * (1 + ρ.im) * N * Y ^ x * Real.exp (x ^ 2) / |x|) * ((1 + |v|) * Real.exp (-v ^ 2)) := by
  have hw : (x : ℂ) + v * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; exact hx0 this
  have hre : ((x : ℂ) + v * I).re = x := by simp
  have him : ((x : ℂ) + v * I).im = v := by simp
  rw [norm_H hρ hY hw, hre, him]
  have hsre : (ρ + ((x : ℂ) + v * I)).re = ρ.re + x := by simp
  have hsim : (ρ + ((x : ℂ) + v * I)).im = ρ.im + v := by simp
  have h1s : 1/2 ≤ ‖1 - (ρ + ((x : ℂ) + v * I))‖ := by
    have := Complex.abs_re_le_norm (1 - (ρ + ((x : ℂ) + v * I)))
    rw [Complex.sub_re, Complex.one_re, hsre] at this
    rcases hx with h | h <;> rw [h] at this <;> norm_num at this <;> linarith
  have hz := zeta_bd (by rw [hsre]; rcases hx with h | h <;> norm_num [h])
    (by rw [hsre]; rcases hx with h | h <;> norm_num [h]) h1s
  rw [hsim] at hz
  have hz' : ‖riemannZeta (ρ + ((x : ℂ) + v * I))‖ ≤ 8 * (1 + ρ.im) * (1 + |v|) := by
    refine hz.trans ?_
    have := abs_add_le ρ.im v
    rw [abs_of_nonneg hγ] at this
    nlinarith [abs_nonneg v]
  have hM := norm_Mx_le N (s := ρ + ((x : ℂ) + v * I))
    (by rw [hsre]; rcases hx with h | h <;> norm_num [h])
  have hnw : |x| ≤ ‖(x : ℂ) + v * I‖ := by
    have := Complex.abs_re_le_norm ((x : ℂ) + v * I); rwa [hre] at this
  have hx0' : 0 < |x| := abs_pos.mpr hx0
  have hYx : 0 < Y ^ x := Real.rpow_pos_of_pos hY x
  have hexp : Real.exp (x ^ 2 - v ^ 2) = Real.exp (x ^ 2) * Real.exp (-v ^ 2) := by
    rw [← Real.exp_add]; ring_nf
  rw [hexp]
  calc ‖riemannZeta (ρ + ((x : ℂ) + v * I))‖ * ‖Mx N (ρ + ((x : ℂ) + v * I))‖ * Y ^ x *
        (Real.exp (x ^ 2) * Real.exp (-v ^ 2)) / ‖(x : ℂ) + v * I‖
      ≤ (8 * (1 + ρ.im) * (1 + |v|)) * N * Y ^ x *
        (Real.exp (x ^ 2) * Real.exp (-v ^ 2)) / |x| := by
        apply div_le_div₀ (by positivity) _ hx0' hnw
        gcongr
    _ = _ := by ring

lemma line_cont {N : ℕ} {ρ : ℂ} {Y : ℝ} (hY : 0 < Y) (hρ1 : ρ ≠ 1)
    {x : ℝ} (hx : ρ.re + x ≠ 1) : Continuous (fun v : ℝ => Hfun N ρ Y (x + v * I)) := by
  refine cont_line fun v => H_diffAt N hY hρ1 ?_
  intro h; have := congrArg Complex.re h; simp at this; exact hx this

lemma line_integrable {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 0 < Y)
    (hγ : 0 ≤ ρ.im) (hρ1 : ρ ≠ 1)
    {x : ℝ} (hx : ρ.re + x = 1/2 ∨ ρ.re + x = 5/2) (hx0 : x ≠ 0) :
    Integrable (fun v : ℝ => Hfun N ρ Y (x + v * I)) := by
  refine (integrable_pg1.const_mul (8 * (1 + ρ.im) * N * Y ^ x * Real.exp (x ^ 2) / |x|)).mono'
    (line_cont hY hρ1 (by rcases hx with h | h <;> rw [h] <;> norm_num)).aestronglyMeasurable
    (Eventually.of_forall fun v => line_bound hρ hY hγ hx hx0 v)

lemma horiz_bound {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 1 ≤ Y) (hγ : 0 ≤ ρ.im)
    {x T : ℝ} (hx1 : 1/2 ≤ ρ.re + x) (hx2 : ρ.re + x ≤ 5/2) (hx3 : -2 ≤ x) (hx4 : x ≤ 2)
    (hT : ρ.im + 2 ≤ |T|) :
    ‖Hfun N ρ Y (x + T * I)‖ ≤
      (8 * (1 + ρ.im) * N * Y ^ (2:ℝ) * Real.exp 4) * ((1 + |T|) * Real.exp (-T ^ 2)) := by
  have hY0 : 0 < Y := by linarith
  have hT1 : 1 ≤ |T| := by linarith
  have hw : (x : ℂ) + T * I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; rw [this] at hT1; simp at hT1; linarith
  have hre : ((x : ℂ) + T * I).re = x := by simp
  have him : ((x : ℂ) + T * I).im = T := by simp
  rw [norm_H hρ hY0 hw, hre, him]
  have hsre : (ρ + ((x : ℂ) + T * I)).re = ρ.re + x := by simp
  have hsim : (ρ + ((x : ℂ) + T * I)).im = ρ.im + T := by simp
  have hgT : 2 ≤ |ρ.im + T| := by
    have := abs_sub_abs_le_abs_sub T (-ρ.im)
    rw [abs_neg, abs_of_nonneg hγ, sub_neg_eq_add, add_comm T] at this
    linarith
  have h1s : 1/2 ≤ ‖1 - (ρ + ((x : ℂ) + T * I))‖ := by
    have := Complex.abs_im_le_norm (1 - (ρ + ((x : ℂ) + T * I)))
    rw [Complex.sub_im, Complex.one_im, hsim, zero_sub, abs_neg] at this
    linarith
  have hz := zeta_bd (by rw [hsre]; exact hx1) (by rw [hsre]; exact hx2) h1s
  rw [hsim] at hz
  have hz' : ‖riemannZeta (ρ + ((x : ℂ) + T * I))‖ ≤ 8 * (1 + ρ.im) * (1 + |T|) := by
    refine hz.trans ?_
    have := abs_add_le ρ.im T
    rw [abs_of_nonneg hγ] at this
    nlinarith [abs_nonneg T]
  have hM := norm_Mx_le N (s := ρ + ((x : ℂ) + T * I)) (by rw [hsre]; linarith)
  have hnw : 1 ≤ ‖(x : ℂ) + T * I‖ := by
    have := Complex.abs_im_le_norm ((x : ℂ) + T * I); rw [him] at this; linarith
  have hYx : Y ^ x ≤ Y ^ (2:ℝ) := Real.rpow_le_rpow_of_exponent_le hY hx4
  have hYx0 : 0 < Y ^ x := Real.rpow_pos_of_pos hY0 x
  have hexp : Real.exp (x ^ 2 - T ^ 2) ≤ Real.exp 4 * Real.exp (-T ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  calc ‖riemannZeta (ρ + ((x : ℂ) + T * I))‖ * ‖Mx N (ρ + ((x : ℂ) + T * I))‖ * Y ^ x *
        Real.exp (x ^ 2 - T ^ 2) / ‖(x : ℂ) + T * I‖
      ≤ ‖riemannZeta (ρ + ((x : ℂ) + T * I))‖ * ‖Mx N (ρ + ((x : ℂ) + T * I))‖ * Y ^ x *
        Real.exp (x ^ 2 - T ^ 2) / 1 := by
        apply div_le_div_of_nonneg_left (by positivity) one_pos hnw
    _ ≤ (8 * (1 + ρ.im) * (1 + |T|)) * N * Y ^ (2:ℝ) * (Real.exp 4 * Real.exp (-T ^ 2)) := by
        rw [div_one]; gcongr
    _ = _ := by ring

lemma horiz_decay {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 1 ≤ Y) (hγ : 0 ≤ ρ.im)
    {xl xr : ℝ} (hlr : xl ≤ xr) (hx1 : 1/2 ≤ ρ.re + xl) (hx2 : ρ.re + xr ≤ 5/2) (hx3 : -2 ≤ xl)
    (hx4 : xr ≤ 2) (l : Filter ℝ) (hl : Tendsto (fun T : ℝ => |T|) l atTop) :
    Tendsto (fun T : ℝ => ∫ x in xl..xr, Hfun N ρ Y (x + T * I)) l (𝓝 0) := by
  set K := 8 * (1 + ρ.im) * N * Y ^ (2:ℝ) * Real.exp 4 with hK
  have hlim : Tendsto (fun T : ℝ => K * ((1 + |T|) * Real.exp (-T ^ 2)) * |xr - xl|) l (𝓝 0) := by
    have := ((tendsto_pg_abs l hl).const_mul K).mul_const |xr - xl|
    simpa using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hl.eventually (eventually_ge_atTop (ρ.im + 2))] with T hT
  refine intervalIntegral.norm_integral_le_of_norm_le_const (fun x hx => ?_)
  rw [Set.uIoc_of_le hlr] at hx
  exact horiz_bound hρ hY hγ (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [hx.1])
    (by linarith [hx.2]) hT

lemma box_bound {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 1 ≤ Y) (hγ : 2 ≤ ρ.im)
    {x y : ℝ} (hx1 : 1/2 ≤ ρ.re + x) (hx2 : ρ.re + x ≤ 5/2) (hx3 : -2 ≤ x) (hx4 : x ≤ 2)
    (hy1 : -ρ.im - 1 ≤ y) (hy2 : y ≤ -ρ.im + 1)
    (h1s : 1/2 ≤ ‖1 - (ρ + ((x : ℂ) + y * I))‖) :
    ‖Hfun N ρ Y (x + y * I)‖ ≤ 16 * N * Y ^ (3:ℝ) * Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2) := by
  have hY0 : 0 < Y := by linarith
  have hy : ρ.im - 1 ≤ |y| := by rw [abs_of_neg (by linarith)]; linarith
  have hw : (x : ℂ) + y * I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this; rw [this] at hy; simp at hy; linarith
  have hre : ((x : ℂ) + y * I).re = x := by simp
  have him : ((x : ℂ) + y * I).im = y := by simp
  rw [norm_H hρ hY0 hw, hre, him]
  have hsre : (ρ + ((x : ℂ) + y * I)).re = ρ.re + x := by simp
  have hsim : (ρ + ((x : ℂ) + y * I)).im = ρ.im + y := by simp
  have hz := zeta_bd (by rw [hsre]; exact hx1) (by rw [hsre]; exact hx2) h1s
  rw [hsim] at hz
  have hz' : ‖riemannZeta (ρ + ((x : ℂ) + y * I))‖ ≤ 16 := by
    refine hz.trans ?_
    have : |ρ.im + y| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith
  have hM := norm_Mx_le N (s := ρ + ((x : ℂ) + y * I)) (by rw [hsre]; linarith)
  have hnw : 1 ≤ ‖(x : ℂ) + y * I‖ := by
    have := Complex.abs_im_le_norm ((x : ℂ) + y * I); rw [him] at this; linarith
  have hYx : Y ^ x ≤ Y ^ (3:ℝ) := Real.rpow_le_rpow_of_exponent_le hY (by linarith)
  have hYx0 : 0 < Y ^ x := Real.rpow_pos_of_pos hY0 x
  have hexp : Real.exp (x ^ 2 - y ^ 2) ≤ Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
    have : (ρ.im - 1) ^ 2 ≤ y ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) hy 2; rwa [sq_abs] at this
    nlinarith
  calc ‖riemannZeta (ρ + ((x : ℂ) + y * I))‖ * ‖Mx N (ρ + ((x : ℂ) + y * I))‖ * Y ^ x *
        Real.exp (x ^ 2 - y ^ 2) / ‖(x : ℂ) + y * I‖
      ≤ ‖riemannZeta (ρ + ((x : ℂ) + y * I))‖ * ‖Mx N (ρ + ((x : ℂ) + y * I))‖ * Y ^ x *
        Real.exp (x ^ 2 - y ^ 2) / 1 := by
        apply div_le_div_of_nonneg_left (by positivity) one_pos hnw
    _ ≤ 16 * N * Y ^ (3:ℝ) * (Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2)) := by
        rw [div_one]; gcongr
    _ = _ := by ring

theorem shift {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 1 ≤ Y) (hγ : 2 ≤ ρ.im)
    (hβ1 : 1/2 < ρ.re) (hβ2 : ρ.re < 1) :
    ‖(∫ v : ℝ, Hfun N ρ Y ((5/2 - ρ.re : ℝ) + v * I)) -
        ∫ v : ℝ, Hfun N ρ Y ((1/2 - ρ.re : ℝ) + v * I)‖ ≤
      8 * (16 * N * Y ^ (3:ℝ) * Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2)) := by
  set xl : ℝ := 1/2 - ρ.re with hxl
  set xr : ℝ := 5/2 - ρ.re with hxr
  set B := 16 * N * Y ^ (3:ℝ) * Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2) with hB
  have hY0 : 0 < Y := by linarith
  have hγ0 : 0 ≤ ρ.im := by linarith
  have hρ1 : ρ ≠ 1 := by
    intro h; have := congrArg Complex.im h; simp at this; linarith
  have hR := line_integrable (N := N) hρ hY0 hγ0 hρ1 (x := xr) (Or.inr (by rw [hxr]; ring))
    (by rw [hxr]; linarith)
  have hL := line_integrable (N := N) hρ hY0 hγ0 hρ1 (x := xl) (Or.inl (by rw [hxl]; ring))
    (by rw [hxl]; linarith)
  have hdiff : ∀ w : ℂ, w.im ≠ -ρ.im → DifferentiableAt ℂ (Hfun N ρ Y) w := by
    intro w hw
    apply H_diffAt N hY0 hρ1
    intro h; have := congrArg Complex.im h; simp at this; apply hw; linarith
  have hlr : xl ≤ xr := by rw [hxl, hxr]; linarith
  have htop := horiz_decay (N := N) hρ hY hγ0 hlr (by rw [hxl]; linarith) (by rw [hxr]; linarith)
    (by rw [hxl]; linarith) (by rw [hxr]; linarith) atTop tendsto_abs_atTop_atTop
  have hbot := horiz_decay (N := N) hρ hY hγ0 hlr (by rw [hxl]; linarith) (by rw [hxr]; linarith)
    (by rw [hxl]; linarith) (by rw [hxr]; linarith) atBot tendsto_abs_atBot_atTop
  have hstrip := strip_identity (Hfun N ρ Y) xl xr (-ρ.im) (-ρ.im + 1) (-ρ.im - 1)
    (by linarith) (by linarith) hdiff hR hL htop hbot
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  have hwidth : |xr - xl| = 2 := by rw [hxl, hxr]; norm_num
  have hhor : ∀ y : ℝ, (y = -ρ.im + 1 ∨ y = -ρ.im - 1) →
      ‖∫ x in xl..xr, Hfun N ρ Y (x + y * I)‖ ≤ B * 2 := by
    intro y hy
    rw [← hwidth]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro x hx
    rw [Set.uIoc_of_le hlr] at hx
    have hsim : (ρ + ((x : ℂ) + y * I)).im = ρ.im + y := by simp
    have h1s : 1/2 ≤ ‖1 - (ρ + ((x : ℂ) + y * I))‖ := by
      have := Complex.abs_im_le_norm (1 - (ρ + ((x : ℂ) + y * I)))
      rw [Complex.sub_im, Complex.one_im, hsim, zero_sub, abs_neg] at this
      have hy1 : |ρ.im + y| = 1 := by
        rcases hy with h | h
        · rw [h, show ρ.im + (-ρ.im + 1) = 1 by ring, abs_one]
        · rw [h, show ρ.im + (-ρ.im - 1) = -1 by ring, abs_neg, abs_one]
      linarith
    rcases hy with h | h <;>
    exact box_bound hρ hY hγ (by rw [hxl] at hx; linarith [hx.1]) (by rw [hxr] at hx; linarith [hx.2])
      (by rw [hxl] at hx; linarith [hx.1]) (by rw [hxr] at hx; linarith [hx.2])
      (by linarith) (by linarith) h1s
  have hvert : ∀ y ∈ Set.uIoc (-ρ.im - 1) (-ρ.im + 1),
      ‖Hfun N ρ Y (xr + y * I) - Hfun N ρ Y (xl + y * I)‖ ≤ 2 * B := by
    intro y hy
    rw [Set.uIoc_of_le (by linarith)] at hy
    have hR' : ‖Hfun N ρ Y (xr + y * I)‖ ≤ B := by
      have h1s : 1/2 ≤ ‖1 - (ρ + ((xr : ℂ) + y * I))‖ := by
        have hre : (1 - (ρ + ((xr : ℂ) + y * I))).re = -(3/2) := by
          simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
          rw [hxr]; ring
        have := Complex.abs_re_le_norm (1 - (ρ + ((xr : ℂ) + y * I)))
        rw [hre] at this; norm_num at this; linarith
      exact box_bound hρ hY hγ (by rw [hxr]; linarith) (by rw [hxr]; linarith)
        (by rw [hxr]; linarith) (by rw [hxr]; linarith) hy.1.le hy.2 h1s
    have hL' : ‖Hfun N ρ Y (xl + y * I)‖ ≤ B := by
      have h1s : 1/2 ≤ ‖1 - (ρ + ((xl : ℂ) + y * I))‖ := by
        have hre : (1 - (ρ + ((xl : ℂ) + y * I))).re = 1/2 := by
          simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.ofReal_re,
            Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
          rw [hxl]; ring
        have := Complex.abs_re_le_norm (1 - (ρ + ((xl : ℂ) + y * I)))
        rw [hre] at this; norm_num at this; linarith
      exact box_bound hρ hY hγ (by rw [hxl]; linarith) (by rw [hxl]; linarith)
        (by rw [hxl]; linarith) (by rw [hxl]; linarith) hy.1.le hy.2 h1s
    calc _ ≤ ‖Hfun N ρ Y (xr + y * I)‖ + ‖Hfun N ρ Y (xl + y * I)‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add hR' hL'
      _ = 2 * B := by ring
  have hmid : ‖∫ y in (-ρ.im - 1)..(-ρ.im + 1),
      (Hfun N ρ Y (xr + y * I) - Hfun N ρ Y (xl + y * I))‖ ≤ 2 * B * 2 := by
    have := intervalIntegral.norm_integral_le_of_norm_le_const hvert
    rwa [show |(-ρ.im + 1) - (-ρ.im - 1)| = 2 by
      rw [show (-ρ.im + 1) - (-ρ.im - 1) = (2:ℝ) by ring]; norm_num] at this
  have h1 : ‖(∫ v : ℝ, Hfun N ρ Y (xr + v * I)) - ∫ v : ℝ, Hfun N ρ Y (xl + v * I)‖ =
      ‖I * ((∫ v : ℝ, Hfun N ρ Y (xr + v * I)) - ∫ v : ℝ, Hfun N ρ Y (xl + v * I))‖ := by
    rw [norm_mul, Complex.norm_I, one_mul]
  rw [h1, hstrip]
  have hb := hhor (-ρ.im - 1) (Or.inr rfl)
  have ha := hhor (-ρ.im + 1) (Or.inl rfl)
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_I, one_mul]
  have hsub := norm_sub_le (∫ x in xl..xr, Hfun N ρ Y (x + ((-ρ.im - 1 : ℝ) : ℂ) * I))
    (∫ x in xl..xr, Hfun N ρ Y (x + ((-ρ.im + 1 : ℝ) : ℂ) * I))
  linarith

end H3Proof

namespace H3Proof

open Real MeasureTheory Complex Filter Topology Set

private noncomputable def gco (N : ℕ) (k : ℕ) : ℂ :=
  if k ≤ N then ((ArithmeticFunction.moebius k : ℤ) : ℂ) else 0

private noncomputable def aco (N : ℕ) : ℕ → ℂ := LSeries.convolution (1 : ℕ → ℂ) (gco N)

lemma norm_gco_le (N k : ℕ) : ‖gco N k‖ ≤ 1 := by
  unfold gco
  split_ifs
  · rw [Complex.norm_intCast]; exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  · simp

lemma gco_zero (N : ℕ) : gco N 0 = 0 := by simp [gco]

lemma aco_eq (N n : ℕ) : aco N n = ∑ d ∈ n.divisors, gco N d := by
  unfold aco
  rw [LSeries.convolution_def]
  simp only [Pi.one_apply, one_mul]
  exact Nat.sum_divisorsAntidiagonal' (fun _ b => gco N b)

lemma aco_zero (N : ℕ) : aco N 0 = 0 := by simp [aco_eq]

lemma norm_aco_le (N n : ℕ) : ‖aco N n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ) := by
  rw [aco_eq, ArithmeticFunction.sigma_zero_apply]
  calc _ ≤ ∑ d ∈ n.divisors, ‖gco N d‖ := norm_sum_le _ _
    _ ≤ ∑ d ∈ n.divisors, (1:ℝ) := sum_le_sum fun d _ => norm_gco_le N d
    _ = _ := by simp

lemma aco_one {N : ℕ} (hN : 1 ≤ N) : aco N 1 = 1 := by
  rw [aco_eq, Nat.divisors_one, sum_singleton]
  simp [gco, hN]

lemma aco_small {N n : ℕ} (h2 : 2 ≤ n) (hn : n ≤ N) : aco N n = 0 := by
  rw [aco_eq]
  have hn0 : n ≠ 0 := by omega
  have h1 : ∀ d ∈ n.divisors, gco N d =
      (ArithmeticFunction.zeta : ArithmeticFunction ℂ) (n / d) *
        (ArithmeticFunction.moebius : ArithmeticFunction ℂ) d := by
    intro d hd
    have hdn : d ≤ n := Nat.divisor_le hd
    have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_mem_divisors hd
    have hq : n / d ≠ 0 := by
      intro h
      have := Nat.div_mul_cancel hdvd
      rw [h, zero_mul] at this; omega
    rw [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply, if_neg hq,
      ArithmeticFunction.intCoe_apply]
    simp [gco, show d ≤ N by omega]
  rw [sum_congr rfl h1, ← Nat.sum_divisorsAntidiagonal'
    (fun a b => (ArithmeticFunction.zeta : ArithmeticFunction ℂ) a *
      (ArithmeticFunction.moebius : ArithmeticFunction ℂ) b),
    ← ArithmeticFunction.mul_apply, ArithmeticFunction.coe_zeta_mul_coe_moebius,
    ArithmeticFunction.one_apply_ne (by omega)]

lemma gco_summable (N : ℕ) (s : ℂ) : LSeriesSummable (gco N) s := by
  unfold LSeriesSummable
  apply summable_of_ne_finset_zero (s := Finset.range (N + 1))
  intro n hn
  rw [Finset.mem_range, not_lt] at hn
  rw [LSeries.term_def₀ (gco_zero N)]
  simp [gco, show ¬ n ≤ N by omega]

lemma LSeries_gco (N : ℕ) (s : ℂ) : LSeries (gco N) s = Mx N s := by
  unfold LSeries Mx
  rw [tsum_eq_sum (s := Finset.Icc 1 N)]
  · refine sum_congr rfl fun n hn => ?_
    rw [LSeries.term_def₀ (gco_zero N)]
    simp [gco, (Finset.mem_Icc.mp hn).2]
  · intro n hn
    rw [LSeries.term_def₀ (gco_zero N)]
    rw [Finset.mem_Icc, not_and_or] at hn
    rcases hn with h | h
    · have : n = 0 := by omega
      subst this; simp [gco_zero]
    · simp [gco, show ¬ n ≤ N by omega]

lemma zeta_M_tsum (N : ℕ) {z : ℂ} (hz : 1 < z.re) :
    riemannZeta z * Mx N z = ∑' n : ℕ, aco N n * (n : ℂ) ^ (-z) := by
  rw [← LSeries_one_eq_riemannZeta hz, ← LSeries_gco N z,
    ← LSeries_convolution' (LSeriesSummable_one_iff.mpr hz) (gco_summable N z)]
  unfold LSeries
  refine tsum_congr fun n => ?_
  have h0 : aco N 0 = 0 := aco_zero N
  exact LSeries.term_def₀ h0 z n

theorem right_line {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 0 < Y) {c : ℝ}
    (hc : 0 < c) (hrc : ρ.re + c = 5/2) :
    (1 / (2 * π : ℂ)) * ∫ v : ℝ, Hfun N ρ Y (c + v * I) =
      ∑' n : ℕ, aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ) := by
  have hY0 : (Y : ℂ) ≠ 0 := by exact_mod_cast hY.ne'
  have hw0 : ∀ v : ℝ, ((c:ℂ) + v * I) ≠ 0 := by
    intro v h; have := congrArg Complex.re h; simp at this; linarith
  have hre : ∀ v : ℝ, (ρ + ((c:ℂ) + v * I)).re = 5/2 := by intro v; simp; linarith

  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℂ, φ = fun v : ℝ => (Y : ℂ) ^ ((c:ℂ) + v * I) *
      Complex.exp (((c:ℂ) + v * I) ^ 2) / ((c:ℂ) + v * I) := ⟨_, rfl⟩
  have hφc : Continuous φ := by
    have hl : Continuous (fun v : ℝ => (c:ℂ) + v * I) := by fun_prop
    rw [hφ]
    exact ((hl.const_cpow (Or.inl hY0)).mul (Complex.continuous_exp.comp (hl.pow 2))).div hl hw0
  have hφn : ∀ v : ℝ, ‖φ v‖ ≤ (Y ^ c * Real.exp (c ^ 2) / c) * Real.exp (-1 * v ^ 2) := by
    intro v
    rw [hφ]
    simp only
    rw [norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY, norm_cexp_sq]
    have hr : ((c:ℂ) + v * I).re = c := by simp
    have hi : ((c:ℂ) + v * I).im = v := by simp
    rw [hr, hi]
    have hn : c ≤ ‖(c:ℂ) + v * I‖ := by
      have := Complex.abs_re_le_norm ((c:ℂ) + v * I); rw [hr, abs_of_pos hc] at this; exact this
    have hXc : 0 < Y ^ c := Real.rpow_pos_of_pos hY _
    calc Y ^ c * Real.exp (c ^ 2 - v ^ 2) / ‖(c:ℂ) + v * I‖
        ≤ Y ^ c * Real.exp (c ^ 2 - v ^ 2) / c :=
          div_le_div_of_nonneg_left (by positivity) hc hn
      _ = _ := by rw [show c ^ 2 - v ^ 2 = c ^ 2 + (-1 * v ^ 2) by ring, Real.exp_add]; ring
  have hφi : Integrable φ :=
    ((integrable_exp_neg_mul_sq one_pos).const_mul (Y ^ c * Real.exp (c ^ 2) / c)).mono'
      hφc.aestronglyMeasurable (Eventually.of_forall hφn)

  obtain ⟨fn, hfn⟩ : ∃ fn : ℕ → ℝ → ℂ, fn = fun (n : ℕ) (v : ℝ) => aco N n *
      (n : ℂ) ^ (-(ρ + ((c:ℂ) + v * I))) * φ v := ⟨_, rfl⟩
  have hpt : ∀ v : ℝ, Hfun N ρ Y ((c:ℂ) + v * I) = ∑' n, fn n v := by
    intro v
    have h1 : 1 < (ρ + ((c:ℂ) + v * I)).re := by rw [hre]; norm_num
    have : Hfun N ρ Y ((c:ℂ) + v * I) =
        (riemannZeta (ρ + ((c:ℂ) + v * I)) * Mx N (ρ + ((c:ℂ) + v * I))) * φ v := by
      rw [H_eq hρ (hw0 v), hφ]; ring
    rw [this, zeta_M_tsum N h1, ← tsum_mul_right, hfn]
  have hnorm : ∀ n : ℕ, ∀ v : ℝ, ‖fn n v‖ = (‖aco N n‖ * (n : ℝ) ^ (-(5/2) : ℝ)) * ‖φ v‖ := by
    intro n v
    simp only [hfn]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [aco_zero]
    · rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re, hre v]
  have hfc : ∀ n : ℕ, Continuous (fn n) := by
    intro n
    rw [hfn]
    simp only
    have hl : Continuous (fun v : ℝ => -(ρ + ((c:ℂ) + v * I))) := by fun_prop
    refine (continuous_const.mul (hl.const_cpow (Or.inr fun v => ?_))).mul hφc
    intro h; have := congrArg Complex.re h; rw [Complex.neg_re, hre v] at this; norm_num at this
  have hfi : ∀ n, Integrable (fn n) := fun n =>
    (hφi.norm.const_mul (‖aco N n‖ * (n : ℝ) ^ (-(5/2) : ℝ))).mono'
      (hfc n).aestronglyMeasurable (Eventually.of_forall fun v => le_of_eq (hnorm n v))
  have hsumm : Summable (fun n : ℕ => ‖aco N n‖ * (n : ℝ) ^ (-(5/2) : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      (Real.summable_nat_rpow.mpr (by norm_num : (-(3/2) : ℝ) < -1))
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [aco_zero, norm_zero, zero_mul]
      positivity
    · have h1 : ‖aco N n‖ ≤ n := by
        have := Nat.card_divisors_le_self n
        rw [← ArithmeticFunction.sigma_zero_apply] at this
        exact (norm_aco_le N n).trans (by exact_mod_cast this)
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      rw [show (-(3/2) : ℝ) = 1 + (-(5/2)) by norm_num, Real.rpow_add hn', Real.rpow_one]
      exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsum2 : Summable (fun n => ∫ v, ‖fn n v‖) := by
    have : (fun n => ∫ v, ‖fn n v‖) = fun n => (‖aco N n‖ * (n : ℝ) ^ (-(5/2) : ℝ)) *
        ∫ v, ‖φ v‖ := by
      funext n; simp_rw [hnorm n]; exact integral_const_mul _ _
    rw [this]; exact hsumm.mul_right _
  have hswap : ∫ v, ∑' n, fn n v = ∑' n, ∫ v, fn n v :=
    (integral_tsum_of_summable_integral_norm hfi hsum2).symm

  have hsc : (1 / (2 * π : ℂ)) * (Real.sqrt π : ℂ) = ((1 / (2 * Real.sqrt π) : ℝ) : ℂ) := by
    have hs0 : Real.sqrt π ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs0' : (Real.sqrt π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
    have hsq : (π : ℂ) = (Real.sqrt π : ℂ) * (Real.sqrt π : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt Real.pi_pos.le]
    rw [hsq]; push_cast; field_simp

  have hterm : ∀ n : ℕ, (1 / (2 * π : ℂ)) * ∫ v, fn n v =
      aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ) := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hfn, aco_zero]
    · have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      obtain ⟨Lg, hL⟩ : ∃ Lg : ℝ, Lg = Real.log ((n : ℝ) / Y) := ⟨_, rfl⟩
      have hLe : (Lg : ℂ) = (Real.log n : ℂ) - (Real.log Y : ℂ) := by
        rw [hL, Real.log_div hnR hY.ne']; push_cast; ring
      have hfn' : ∀ v : ℝ, fn n v = (aco N n * (n : ℂ) ^ (-ρ)) *
          (Complex.exp (((c:ℂ) + v * I) ^ 2 - ((c:ℂ) + v * I) * Lg) /
            ((c:ℂ) + v * I)) := by
        intro v
        simp only [hfn, hφ]
        rw [hLe, neg_add, Complex.cpow_add _ _ hn0,
          Complex.cpow_def_of_ne_zero hn0 (-((c:ℂ) + v * I)),
          Complex.cpow_def_of_ne_zero hY0, ← Complex.natCast_log, ← Complex.ofReal_log hY.le]
        rw [show ((c:ℂ) + v * I) ^ 2 - ((c:ℂ) + v * I) *
            ((Real.log n : ℂ) - (Real.log Y : ℂ)) =
            (Real.log n : ℂ) * (-((c:ℂ) + v * I)) +
              ((Real.log Y : ℂ) * ((c:ℂ) + v * I) + ((c:ℂ) + v * I) ^ 2) by ring]
        rw [Complex.exp_add, Complex.exp_add]
        ring
      have hC : ∫ u in Set.Ioi (0:ℝ), Complex.exp (-((Lg + u : ℝ) : ℂ) ^ 2 / 4) =
          ((∫ u in Set.Ioi (0:ℝ), Real.exp (-(Lg + u) ^ 2 / 4) : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]
        refine integral_congr_ae (Eventually.of_forall fun u => ?_)
        simp only
        push_cast
        try ring_nf
      calc (1 / (2 * π : ℂ)) * ∫ v, fn n v
          = (1 / (2 * π : ℂ)) * ((aco N n * (n : ℂ) ^ (-ρ)) *
              ∫ v : ℝ, Complex.exp (((c:ℂ) + v * I) ^ 2 - ((c:ℂ) + v * I) * Lg) /
                ((c:ℂ) + v * I)) := by
            simp_rw [hfn']; rw [integral_const_mul]
        _ = (1 / (2 * π : ℂ)) * ((aco N n * (n : ℂ) ^ (-ρ)) *
              ((Real.sqrt π : ℂ) * ∫ u : ℝ in Set.Ioi 0,
                Complex.exp (-((Lg + u : ℝ) : ℂ) ^ 2 / 4))) := by
            rw [mellin_pos hc Lg]
        _ = (aco N n * (n : ℂ) ^ (-ρ)) *
              (((1 / (2 * π : ℂ)) * (Real.sqrt π : ℂ)) *
                ∫ u : ℝ in Set.Ioi 0, Complex.exp (-((Lg + u : ℝ) : ℂ) ^ 2 / 4)) := by ring
        _ = _ := by
            rw [hsc, hC, Vfun, ← hL]
            push_cast
            ring
  calc (1 / (2 * π : ℂ)) * ∫ v : ℝ, Hfun N ρ Y ((c:ℂ) + v * I)
      = (1 / (2 * π : ℂ)) * ∫ v : ℝ, ∑' n, fn n v := by simp_rw [hpt]
    _ = (1 / (2 * π : ℂ)) * ∑' n, ∫ v : ℝ, fn n v := by rw [hswap]
    _ = ∑' n, (1 / (2 * π : ℂ)) * ∫ v : ℝ, fn n v := by rw [tsum_mul_left]
    _ = _ := tsum_congr hterm

end H3Proof

namespace H3Proof

open Real MeasureTheory Complex Filter Topology Set

private noncomputable def Gfun (N : ℕ) (t : ℝ) : ℝ :=
  ‖riemannZeta (1 / 2 + I * t) * Mx N (1 / 2 + I * t)‖

lemma G_nonneg (N : ℕ) (t : ℝ) : 0 ≤ Gfun N t := norm_nonneg _

lemma G_cont (N : ℕ) : Continuous (Gfun N) := by
  unfold Gfun
  have hl : Continuous (fun t : ℝ => (1 / 2 : ℂ) + I * t) := by fun_prop
  refine Continuous.norm (Continuous.mul ?_ ((Mx_differentiable N).continuous.comp hl))
  refine continuous_iff_continuousAt.2 fun t => ?_
  have hne : (1 / 2 : ℂ) + I * t ≠ 1 := by
    intro h; have := congrArg Complex.re h; norm_num at this
  exact ContinuousAt.comp (g := riemannZeta) (differentiableAt_riemannZeta hne).continuousAt
    hl.continuousAt

lemma G_le (N : ℕ) (t : ℝ) : Gfun N t ≤ 8 * N * (1 + |t|) := by
  unfold Gfun; rw [norm_mul]
  have hre : ((1 / 2 : ℂ) + I * t).re = 1/2 := by simp
  have him : ((1 / 2 : ℂ) + I * t).im = t := by simp
  have h1s : 1/2 ≤ ‖1 - ((1 / 2 : ℂ) + I * t)‖ := by
    have := Complex.abs_re_le_norm (1 - ((1 / 2 : ℂ) + I * t))
    rw [Complex.sub_re, Complex.one_re, hre] at this; norm_num at this; linarith
  have hz := zeta_bd (by rw [hre]) (by rw [hre]; norm_num) h1s
  rw [him] at hz
  have hM := norm_Mx_le N (s := (1 / 2 : ℂ) + I * t) (by rw [hre]; norm_num)
  calc _ ≤ 8 * (1 + |t|) * N := mul_le_mul hz hM (norm_nonneg _) (by positivity)
    _ = _ := by ring

lemma G_le' (N : ℕ) {γ : ℝ} (hγ : 0 ≤ γ) (v : ℝ) :
    Gfun N (v + γ) ≤ 8 * N * (1 + γ) * (1 + |v|) := by
  refine (G_le N (v + γ)).trans ?_
  have := abs_add_le v γ
  rw [abs_of_nonneg hγ] at this
  have hN : (0:ℝ) ≤ N := Nat.cast_nonneg N
  nlinarith [abs_nonneg v, mul_nonneg hN (abs_nonneg v)]

lemma left_pt {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 0 < Y) {η : ℝ}
    (hη : 0 < η) (hβ1 : 1/2 + η ≤ ρ.re) (hβ2 : ρ.re ≤ 1) (v : ℝ) :
    ‖Hfun N ρ Y ((1/2 - ρ.re : ℝ) + v * I)‖ ≤
      (Real.exp (1/4) / η) * Y ^ (1/2 - ρ.re) * (Gfun N (v + ρ.im) * Real.exp (-v ^ 2)) := by
  have hw : ((1/2 - ρ.re : ℝ) : ℂ) + v * I ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hre : (((1/2 - ρ.re : ℝ) : ℂ) + v * I).re = 1/2 - ρ.re := by simp
  have him : (((1/2 - ρ.re : ℝ) : ℂ) + v * I).im = v := by simp
  rw [norm_H hρ hY hw, hre, him]
  have hs : ρ + (((1/2 - ρ.re : ℝ) : ℂ) + v * I) = 1 / 2 + I * ((v + ρ.im : ℝ) : ℂ) := by
    apply Complex.ext <;> simp; ring
  rw [hs]
  have hG : ‖riemannZeta (1 / 2 + I * ((v + ρ.im : ℝ) : ℂ))‖ *
      ‖Mx N (1 / 2 + I * ((v + ρ.im : ℝ) : ℂ))‖ = Gfun N (v + ρ.im) := by
    unfold Gfun; rw [norm_mul]
  rw [hG]
  have hnw : η ≤ ‖((1/2 - ρ.re : ℝ) : ℂ) + v * I‖ := by
    have := Complex.abs_re_le_norm (((1/2 - ρ.re : ℝ) : ℂ) + v * I)
    rw [hre, abs_of_neg (by linarith)] at this; linarith
  have hexp : Real.exp ((1/2 - ρ.re) ^ 2 - v ^ 2) ≤ Real.exp (1/4) * Real.exp (-v ^ 2) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
  have hG0 : 0 ≤ Gfun N (v + ρ.im) := norm_nonneg _
  have hYx : 0 < Y ^ (1/2 - ρ.re) := Real.rpow_pos_of_pos hY _
  calc Gfun N (v + ρ.im) * Y ^ (1/2 - ρ.re) * Real.exp ((1/2 - ρ.re) ^ 2 - v ^ 2) /
        ‖((1/2 - ρ.re : ℝ) : ℂ) + v * I‖
      ≤ Gfun N (v + ρ.im) * Y ^ (1/2 - ρ.re) * (Real.exp (1/4) * Real.exp (-v ^ 2)) / η := by
        apply div_le_div₀ (by positivity) _ hη hnw
        gcongr
    _ = _ := by ring

private noncomputable def K0 : ℝ := ∫ v : ℝ, (1 + |v|) * Real.exp (-(1/2) * v ^ 2)

lemma K0_nonneg : 0 ≤ K0 := integral_nonneg fun v => by positivity

theorem left_line {N : ℕ} {ρ : ℂ} {Y : ℝ} (hρ : riemannZeta ρ = 0) (hY : 0 < Y) {η : ℝ}
    (hη : 0 < η) (hβ1 : 1/2 + η ≤ ρ.re) (hβ2 : ρ.re ≤ 1) (hγ : 1 ≤ ρ.im) :
    ‖∫ v : ℝ, Hfun N ρ Y ((1/2 - ρ.re : ℝ) + v * I)‖ ≤
      (Real.exp (1/4) / η) * Y ^ (1/2 - ρ.re) *
        ((∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im), Gfun N t) +
          8 * N * (1 + ρ.im) * Real.exp (-(Real.log ρ.im) ^ 2 / 2) * K0) := by
  have hγ0 : 0 ≤ ρ.im := by linarith
  have hℓ : 0 ≤ Real.log ρ.im := Real.log_nonneg hγ
  set ℓ := Real.log ρ.im with hℓdef
  set A := Real.exp (1/4) / η * Y ^ (1/2 - ρ.re) with hA
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  have hGc : Continuous (fun v : ℝ => Gfun N (v + ρ.im)) := (G_cont N).comp (by fun_prop)
  have hfi : Integrable (fun v : ℝ => Gfun N (v + ρ.im) * Real.exp (-v ^ 2)) := by
    refine (integrable_pg1.const_mul (8 * N * (1 + ρ.im))).mono'
      (hGc.mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (G_nonneg N _) (Real.exp_pos _).le)]
    have := G_le' N hγ0 v
    calc Gfun N (v + ρ.im) * Real.exp (-v ^ 2) ≤ 8 * N * (1 + ρ.im) * (1 + |v|) *
          Real.exp (-v ^ 2) := mul_le_mul_of_nonneg_right this (Real.exp_pos _).le
      _ = _ := by ring

  have step1 : ‖∫ v : ℝ, Hfun N ρ Y ((1/2 - ρ.re : ℝ) + v * I)‖ ≤
      A * ∫ v : ℝ, Gfun N (v + ρ.im) * Real.exp (-v ^ 2) := by
    rw [← integral_const_mul]
    exact norm_integral_le_of_norm_le (hfi.const_mul A)
      (Eventually.of_forall fun v => left_pt hρ hY hη hβ1 hβ2 v)

  set tl : ℝ → ℝ := fun v => 8 * N * (1 + ρ.im) * Real.exp (-ℓ ^ 2 / 2) *
    ((1 + |v|) * Real.exp (-(1/2) * v ^ 2)) with htl
  have htli : Integrable tl := (integrable_pg (by norm_num : (0:ℝ) < 1/2)).const_mul _
  have hind : Integrable ((Set.Ioc (-ℓ) ℓ).indicator (fun v => Gfun N (v + ρ.im))) :=
    ((hGc.integrableOn_Icc (a := -ℓ) (b := ℓ)).mono_set Set.Ioc_subset_Icc_self).integrable_indicator
      measurableSet_Ioc
  have hpt : ∀ v : ℝ, Gfun N (v + ρ.im) * Real.exp (-v ^ 2) ≤
      (Set.Ioc (-ℓ) ℓ).indicator (fun v => Gfun N (v + ρ.im)) v + tl v := by
    intro v
    have htl0 : 0 ≤ tl v := by rw [htl]; positivity
    have hG0 : 0 ≤ Gfun N (v + ρ.im) := norm_nonneg _
    by_cases hv : v ∈ Set.Ioc (-ℓ) ℓ
    · rw [Set.indicator_of_mem hv]
      have : Real.exp (-v ^ 2) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
      nlinarith
    · rw [Set.indicator_of_notMem hv, zero_add]
      have hv2 : ℓ ^ 2 ≤ v ^ 2 := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hv
        rcases hv with h | h <;> nlinarith
      have he : Real.exp (-v ^ 2) ≤ Real.exp (-ℓ ^ 2 / 2) * Real.exp (-(1/2) * v ^ 2) := by
        rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
      have hGv := G_le' N hγ0 v
      rw [htl]
      calc Gfun N (v + ρ.im) * Real.exp (-v ^ 2)
          ≤ (8 * N * (1 + ρ.im) * (1 + |v|)) *
            (Real.exp (-ℓ ^ 2 / 2) * Real.exp (-(1/2) * v ^ 2)) :=
            mul_le_mul hGv he (Real.exp_pos _).le (by positivity)
        _ = _ := by ring
  have step2 : ∫ v : ℝ, Gfun N (v + ρ.im) * Real.exp (-v ^ 2) ≤
      (∫ t in (ρ.im - ℓ)..(ρ.im + ℓ), Gfun N t) +
        8 * N * (1 + ρ.im) * Real.exp (-ℓ ^ 2 / 2) * K0 := by
    refine (integral_mono hfi (hind.add htli) hpt).trans (le_of_eq ?_)
    rw [integral_add' hind htli, integral_indicator measurableSet_Ioc,
      ← intervalIntegral.integral_of_le (by linarith), htl, integral_const_mul,
      intervalIntegral.integral_comp_add_right (fun t => Gfun N t) ρ.im]
    rw [show -ℓ + ρ.im = ρ.im - ℓ by ring, show ℓ + ρ.im = ρ.im + ℓ by ring]
    rfl
  calc _ ≤ A * ∫ v : ℝ, Gfun N (v + ρ.im) * Real.exp (-v ^ 2) := step1
    _ ≤ A * ((∫ t in (ρ.im - ℓ)..(ρ.im + ℓ), Gfun N t) +
        8 * N * (1 + ρ.im) * Real.exp (-ℓ ^ 2 / 2) * K0) := mul_le_mul_of_nonneg_left step2 hA0

private noncomputable def S2 : ℝ := ∑' i : ℕ, 1 / ((i : ℝ) + 1) ^ 2

lemma summable_S2 : Summable (fun i : ℕ => 1 / ((i : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
  refine this.congr fun i => ?_
  push_cast; ring

lemma tail_term {N : ℕ} {ρ : ℂ} {Y η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1/4) (hβ : 0 ≤ ρ.re)
    (hY : 1 < Y) (hlog : 25 / η ^ 2 ≤ Real.log Y) {n : ℕ} (hn : Y ^ (1 + η) < n) :
    ‖aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ)‖ ≤ 1 / (Y * (n:ℝ) ^ 2) := by
  have hY0 : 0 < Y := by linarith
  have hYle : Y ≤ Y ^ (1 + η) := by
    calc Y = Y ^ (1:ℝ) := (Real.rpow_one Y).symm
      _ ≤ Y ^ (1 + η) := Real.rpow_le_rpow_of_exponent_le hY.le (by linarith)
  have hnY : Y < n := lt_of_le_of_lt hYle hn
  have hn0 : (0:ℝ) < n := by linarith
  have hn1 : 0 < n := by exact_mod_cast hn0
  rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hn1, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (V_nonneg _)]
  have ha : ‖aco N n‖ ≤ n := by
    have := Nat.card_divisors_le_self n
    rw [← ArithmeticFunction.sigma_zero_apply] at this
    exact (norm_aco_le N n).trans (by exact_mod_cast this)
  have hp : (n:ℝ) ^ (-ρ).re ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn1) (by simp; linarith)
  have hV : Vfun (n / Y) ≤ Real.exp (-(Real.log (n / Y)) ^ 2 / 4) :=
    V_le_exp (by rw [le_div_iff₀ hY0]; linarith)
  have hlY : 0 < Real.log Y := Real.log_pos hY
  have hln : (1 + η) * Real.log Y < Real.log n := by
    have := Real.log_lt_log (Real.rpow_pos_of_pos hY0 _) hn
    rwa [Real.log_rpow hY0] at this
  have hL : Real.log (n / Y) = Real.log n - Real.log Y := Real.log_div hn0.ne' hY0.ne'
  have hη2 : 0 < η ^ 2 := by positivity
  have hlnge : 25 / η ^ 2 ≤ Real.log n := by linarith [mul_pos hη hlY]
  have key : 3 * Real.log n + Real.log Y ≤ (Real.log n - Real.log Y) ^ 2 / 4 := by
    have h0 : 0 ≤ Real.log n - Real.log Y := by linarith [mul_pos hη hlY]
    have h1 : η * Real.log n ≤ (Real.log n - Real.log Y) * (5/4) := by
      nlinarith [mul_le_mul_of_nonneg_left hη4 h0]
    have h3 : 25 ≤ η ^ 2 * Real.log n := by
      have := (div_le_iff₀ hη2).mp hlnge; linarith
    have h4 : 4/5 * η * Real.log n ≤ Real.log n - Real.log Y := by linarith
    have h5 : (4/5 * η * Real.log n) ^ 2 ≤ (Real.log n - Real.log Y) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h4 2
    nlinarith
  have hE : Real.exp (-(3 * Real.log n + Real.log Y)) = 1 / ((n:ℝ) ^ 3 * Y) := by
    rw [Real.exp_neg, show 3 * Real.log n + Real.log Y =
      Real.log n + Real.log n + Real.log n + Real.log Y by ring, Real.exp_add, Real.exp_add,
      Real.exp_add, Real.exp_log hn0, Real.exp_log hY0]
    ring
  calc ‖aco N n‖ * (n:ℝ) ^ (-ρ).re * Vfun (n / Y)
      ≤ n * 1 * Real.exp (-(Real.log (n / Y)) ^ 2 / 4) :=
        mul_le_mul (mul_le_mul ha hp (by positivity) (by positivity)) hV (V_nonneg _)
          (by positivity)
    _ ≤ n * 1 * Real.exp (-(3 * Real.log n + Real.log Y)) := by
        gcongr
        rw [hL]; linarith
    _ = 1 / (Y * (n:ℝ) ^ 2) := by rw [hE]; field_simp

lemma tail_sum {N : ℕ} {ρ : ℂ} {Y η : ℝ} (hη : 0 < η) (hη4 : η ≤ 1/4) (hβ : 0 ≤ ρ.re)
    (hY : 1 < Y) (hlog : 25 / η ^ 2 ≤ Real.log Y) :
    Summable (fun n : ℕ => aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ)) ∧
    ‖∑' i : ℕ, (fun n : ℕ => aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ))
        (i + (⌊Y ^ (1 + η)⌋₊ + 1))‖ ≤ S2 / Y := by
  set f := fun n : ℕ => aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ) with hf
  set K := ⌊Y ^ (1 + η)⌋₊ + 1 with hK
  have hY0 : 0 < Y := by linarith
  have hb : ∀ i : ℕ, ‖f (i + K)‖ ≤ (1 / Y) * (1 / ((i:ℝ) + 1) ^ 2) := by
    intro i
    have hlt : Y ^ (1 + η) < ((i + K : ℕ) : ℝ) := by
      have h1 := Nat.lt_floor_add_one (Y ^ (1 + η))
      have h2 : ((⌊Y ^ (1 + η)⌋₊ : ℕ) : ℝ) + 1 ≤ ((i + K : ℕ) : ℝ) := by
        rw [hK]; push_cast; linarith [(Nat.cast_nonneg i : (0:ℝ) ≤ i)]
      linarith
    refine (tail_term (N := N) hη hη4 hβ hY hlog hlt).trans ?_
    have hi : (i:ℝ) + 1 ≤ ((i + K : ℕ) : ℝ) := by rw [hK]; push_cast; linarith
    rw [one_div_mul_one_div]
    apply one_div_le_one_div_of_le (by positivity)
    gcongr
  have hg : Summable (fun i : ℕ => (1 / Y) * (1 / ((i:ℝ) + 1) ^ 2)) := summable_S2.mul_left _
  have hs : Summable (fun i : ℕ => f (i + K)) := Summable.of_norm_bounded hg hb
  refine ⟨(summable_nat_add_iff K).mp hs, ?_⟩
  calc ‖∑' i, f (i + K)‖ ≤ ∑' i, ‖f (i + K)‖ := norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' i : ℕ, (1 / Y) * (1 / ((i:ℝ) + 1) ^ 2) := hs.norm.tsum_le_tsum hb hg
    _ = S2 / Y := by rw [tsum_mul_left, S2]; ring

lemma dirichlet_split {N NZ : ℕ} (hN : 1 ≤ N) (hNZ : N ≤ NZ) (ρ : ℂ) (Y : ℝ) :
    ∑ n ∈ Finset.range (NZ + 1), aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ) =
      (Vfun (1 / Y) : ℂ) +
        ∑ n ∈ Finset.Ioc N NZ, aco N n * (n : ℂ) ^ (-ρ) * (Vfun (n / Y) : ℂ) := by
  have hI : Finset.Ico (N + 1) (NZ + 1) = Finset.Ioc N NZ := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  rw [← sum_range_add_sum_Ico _ (by omega : N + 1 ≤ NZ + 1), hI]
  congr 1
  rw [sum_eq_single 1]
  · simp [aco_one hN]
  · intro n hn hn1
    rw [Finset.mem_range] at hn
    rcases Nat.lt_or_ge n 2 with h | h
    · have : n = 0 := by omega
      subst this; simp [aco_zero]
    · rw [aco_small h (by omega)]; simp
  · intro h; exfalso; apply h; rw [Finset.mem_range]; omega

lemma tend1 : Tendsto (fun x : ℝ => x ^ 7 * Real.exp (-(x - 1) ^ 2)) atTop (𝓝 0) := by
  have h := tendsto_pow_mul_exp_neg_atTop_nhds_zero 7
  refine squeeze_zero' ?_ ?_ h
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; positivity
  · filter_upwards [eventually_ge_atTop (3:ℝ)] with x hx
    gcongr
    nlinarith

lemma tend2 : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-(Real.log x) ^ 2 / 2)) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ tendsto_inv_atTop_zero
  · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx; positivity
  · filter_upwards [eventually_ge_atTop (Real.exp 6)] with x hx
    have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx
    have hl : 6 ≤ Real.log x := by
      rw [← Real.log_exp 6]; exact Real.log_le_log (Real.exp_pos _) hx
    have h1 : x ^ 2 * Real.exp (-(Real.log x) ^ 2 / 2) =
        Real.exp (Real.log x + Real.log x + (-(Real.log x) ^ 2 / 2)) := by
      rw [Real.exp_add, Real.exp_add, Real.exp_log hx0]; ring
    have h2 : x⁻¹ = Real.exp (-Real.log x) := by rw [Real.exp_neg, Real.exp_log hx0]
    rw [h1, h2]
    apply Real.exp_le_exp.mpr
    nlinarith

end H3Proof

set_option maxHeartbeats 1000000 in
open Real MeasureTheory Complex Filter Topology Set in
theorem detection : DetStmt := by
  intro η hη hη4
  set C₁ : ℝ := Real.exp (1/4) / (2 * π * η) with hC₁
  have hC₁0 : 0 < C₁ := by positivity
  have hK0 := H3Proof.K0_nonneg
  set ε₁ : ℝ := 1 / (1000 * Real.exp 4) with hε₁
  set ε₂ : ℝ := 1 / (128 * (C₁ * H3Proof.K0 + 1)) with hε₂
  have hε₁0 : 0 < ε₁ := by positivity
  have hε₂0 : 0 < ε₂ := by positivity
  have hev : ∀ᶠ x : ℝ in atTop, Real.exp 12 ≤ x ∧ x ^ 7 * Real.exp (-(x - 1) ^ 2) ≤ ε₁ ∧
      x ^ 2 * Real.exp (-(Real.log x) ^ 2 / 2) ≤ ε₂ ∧ 25 / η ^ 2 ≤ Real.log x ∧
      8 * H3Proof.S2 ≤ x :=
    (eventually_ge_atTop _).and ((((tendsto_order.1 H3Proof.tend1).2 ε₁ hε₁0).mono
      (fun x hx => hx.le)).and ((((tendsto_order.1 H3Proof.tend2).2 ε₂ hε₂0).mono
      (fun x hx => hx.le)).and ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop _)).and
      (eventually_ge_atTop _))))
  obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.1 hev
  refine ⟨2 + 2 * C₁, T₀, by positivity, fun X Y hX hXY => ?_⟩
  obtain ⟨hX12, -, -, -, -⟩ := hT₀ X hX
  obtain ⟨hY12, -, -, hYlog, hYS⟩ := hT₀ Y (hX.trans hXY)
  have h1e : 1 < Real.exp 12 := by linarith [Real.add_one_le_exp (12:ℝ)]
  have hX1 : 1 ≤ X := h1e.le.trans hX12
  have hY1 : 1 < Y := lt_of_lt_of_le h1e hY12
  have hY0 : 0 < Y := by linarith
  set N := ⌊X⌋₊ with hNdef
  set NZ := ⌊Y ^ (1 + η)⌋₊ with hNZdef
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hX1)
  have hNX : (N:ℝ) ≤ X := Nat.floor_le (by linarith)
  have hXZ : X ≤ Y ^ (1 + η) := hXY.trans (by
      calc Y = Y ^ (1:ℝ) := (Real.rpow_one Y).symm
        _ ≤ Y ^ (1 + η) := Real.rpow_le_rpow_of_exponent_le hY1.le (by linarith))
  have hNNZ : N ≤ NZ := Nat.floor_le_floor hXZ
  refine ⟨fun n => 2 * H3Proof.aco N n * (H3Proof.Vfun (n / Y) : ℂ), fun n => ?_, ?_⟩
  ·
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (H3Proof.V_nonneg _)]
    have h2 : ‖(2:ℂ)‖ = 2 := by norm_num
    rw [h2]
    have ha := H3Proof.norm_aco_le N n
    have hV := H3Proof.V_le_one (n / Y)
    have hV0 := H3Proof.V_nonneg (n / Y)
    have hs : (0:ℝ) ≤ (ArithmeticFunction.sigma 0 n : ℝ) := Nat.cast_nonneg _
    calc 2 * ‖H3Proof.aco N n‖ * H3Proof.Vfun (n / Y) ≤
          2 * (ArithmeticFunction.sigma 0 n : ℝ) * 1 := by gcongr
      _ ≤ (2 + 2 * C₁) * (ArithmeticFunction.sigma 0 n : ℝ) := by nlinarith
  · intro ρ hρ hβ hγX hYγ
    obtain ⟨hγ12, hγ7, hγ2, -, -⟩ := hT₀ ρ.im (hX.trans hγX)
    have h13 : (13:ℝ) ≤ Real.exp 12 := by linarith [Real.add_one_le_exp (12:ℝ)]
    have hγ1 : 1 ≤ ρ.im := by linarith
    have hγ2' : 2 ≤ ρ.im := by linarith
    have hβ1 : ρ.re < 1 := by
      by_contra h; exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp h) hρ
    have hβ0 : 1/2 < ρ.re := by linarith

    have hshift := H3Proof.shift (N := N) hρ hY1.le hγ2' hβ0 hβ1
    have hright := H3Proof.right_line (N := N) hρ hY0 (c := 5/2 - ρ.re) (by linarith) (by ring)
    have hleft := H3Proof.left_line (N := N) hρ hY0 hη hβ hβ1.le hγ1
    obtain ⟨hsum, htail⟩ := H3Proof.tail_sum (N := N) (ρ := ρ) hη hη4 (by linarith) hY1 hYlog
    have hsplit := H3Proof.dirichlet_split hN1 hNNZ ρ Y
    set F : ℕ → ℂ := fun n => H3Proof.aco N n * (n : ℂ) ^ (-ρ) * (H3Proof.Vfun (n / Y) : ℂ)
      with hF
    have hD := hsum.sum_add_tsum_nat_add (NZ + 1)
    set IR := ∫ v : ℝ, H3Proof.Hfun N ρ Y (((5/2 - ρ.re : ℝ) : ℂ) + v * I) with hIR
    set IL := ∫ v : ℝ, H3Proof.Hfun N ρ Y (((1/2 - ρ.re : ℝ) : ℂ) + v * I) with hIL
    set S' := ∑ n ∈ Finset.Ioc N NZ, F n with hS'
    set tl := ∑' i : ℕ, F (i + (NZ + 1)) with htl
    set J := ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im), H3Proof.Gfun N t with hJ
    have heq : ((H3Proof.Vfun (1 / Y) : ℝ) : ℂ) =
        (1 / (2 * π : ℂ)) * (IR - IL) + (1 / (2 * π : ℂ)) * IL - S' - tl := by
      linear_combination (-1 : ℂ) * hright + hD - hsplit
    have hn2π : ‖(1 / (2 * π : ℂ))‖ = 1 / (2 * π) := by
      rw [show (1 / (2 * π : ℂ)) = ((1 / (2 * π) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hVle : H3Proof.Vfun (1 / Y) ≤
        1 / (2 * π) * ‖IR - IL‖ + 1 / (2 * π) * ‖IL‖ + ‖S'‖ + ‖tl‖ := by
      have h0 : H3Proof.Vfun (1 / Y) = ‖((H3Proof.Vfun (1 / Y) : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (H3Proof.V_nonneg _)]
      rw [h0, heq]
      calc _ ≤ ‖(1 / (2 * π : ℂ)) * (IR - IL) + (1 / (2 * π : ℂ)) * IL - S'‖ + ‖tl‖ :=
            norm_sub_le _ _
        _ ≤ ‖(1 / (2 * π : ℂ)) * (IR - IL) + (1 / (2 * π : ℂ)) * IL‖ + ‖S'‖ + ‖tl‖ := by
            gcongr; exact norm_sub_le _ _
        _ ≤ ‖(1 / (2 * π : ℂ)) * (IR - IL)‖ + ‖(1 / (2 * π : ℂ)) * IL‖ + ‖S'‖ + ‖tl‖ := by
            gcongr; exact norm_add_le _ _
        _ = _ := by rw [norm_mul, norm_mul, hn2π]

    have hlogY : 12 ≤ Real.log Y := by
      rw [← Real.log_exp 12]; exact Real.log_le_log (Real.exp_pos _) hY12
    have he2 : (3:ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2:ℝ)]
    have he4 : Real.exp 4 = Real.exp 2 * Real.exp 2 := by rw [← Real.exp_add]; norm_num
    have hVY : H3Proof.Vfun Y ≤ 1 / 8 := by
      refine (H3Proof.V_le_exp hY1.le).trans ?_
      have h16 : (4:ℝ) ^ 2 ≤ (Real.log Y) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
      calc Real.exp (-(Real.log Y) ^ 2 / 4) ≤ Real.exp (-4) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = 1 / Real.exp 4 := by rw [Real.exp_neg]; ring
        _ ≤ 1 / 8 := by
            apply one_div_le_one_div_of_le (by norm_num)
            rw [he4]
            calc (8:ℝ) ≤ 3 * 3 := by norm_num
              _ ≤ Real.exp 2 * Real.exp 2 := mul_le_mul he2 he2 (by norm_num) (by positivity)
    have hVinv := H3Proof.V_inv hY0

    have hπ : 3 < π := Real.pi_gt_three
    have hY3 : Y ^ (3:ℝ) ≤ ρ.im ^ 6 := by
      rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      calc Y ^ 3 ≤ (ρ.im ^ 2) ^ 3 := pow_le_pow_left₀ hY0.le hYγ 3
        _ = ρ.im ^ 6 := by ring
    have hB : 1 / (2 * π) * ‖IR - IL‖ ≤ 1 / 8 := by
      have h1 : ‖IR - IL‖ ≤ 128 * Real.exp 4 * (ρ.im ^ 7 * Real.exp (-(ρ.im - 1) ^ 2)) := by
        refine hshift.trans ?_
        have hNγ : (N:ℝ) ≤ ρ.im := hNX.trans hγX
        have hE : 0 ≤ Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2) := by positivity
        calc 8 * (16 * (N:ℝ) * Y ^ (3:ℝ) * Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2))
            = 128 * ((N:ℝ) * Y ^ (3:ℝ)) * (Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2)) := by ring
          _ ≤ 128 * (ρ.im * ρ.im ^ 6) * (Real.exp 4 * Real.exp (-(ρ.im - 1) ^ 2)) := by
              gcongr
          _ = _ := by ring
      have h2 : 128 * Real.exp 4 * (ρ.im ^ 7 * Real.exp (-(ρ.im - 1) ^ 2)) ≤ 128 / 1000 := by
        calc 128 * Real.exp 4 * (ρ.im ^ 7 * Real.exp (-(ρ.im - 1) ^ 2))
            ≤ 128 * Real.exp 4 * ε₁ := by gcongr
          _ = 128 / 1000 := by rw [hε₁]; field_simp
      have h3 : 1 / (2 * π) ≤ 1 / 6 := one_div_le_one_div_of_le (by norm_num) (by linarith)
      calc 1 / (2 * π) * ‖IR - IL‖ ≤ 1 / 6 * (128 / 1000) :=
            mul_le_mul h3 (h1.trans h2) (norm_nonneg _) (by norm_num)
        _ ≤ 1 / 8 := by norm_num

    have hxl : Y ^ (1 / 2 - ρ.re) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hY1.le (by linarith)
    have hxl0 : 0 ≤ Y ^ (1 / 2 - ρ.re) := (Real.rpow_pos_of_pos hY0 _).le
    have hℓ : 0 ≤ Real.log ρ.im := Real.log_nonneg hγ1
    have hJ0 : 0 ≤ J := by
      rw [hJ]
      exact intervalIntegral.integral_nonneg (by linarith) (fun t _ => H3Proof.G_nonneg N t)
    set Kt := 8 * (N:ℝ) * (1 + ρ.im) * Real.exp (-(Real.log ρ.im) ^ 2 / 2) * H3Proof.K0 with hKt
    have hKt0 : 0 ≤ Kt := by rw [hKt]; positivity
    have hKt : C₁ * Kt ≤ 1 / 8 := by
      have hNγ : (N:ℝ) ≤ ρ.im := hNX.trans hγX
      have h1 : Kt ≤ 16 * H3Proof.K0 * (ρ.im ^ 2 * Real.exp (-(Real.log ρ.im) ^ 2 / 2)) := by
        rw [hKt]
        have hE := Real.exp_pos (-(Real.log ρ.im) ^ 2 / 2)
        have : (N:ℝ) * (1 + ρ.im) ≤ ρ.im * (2 * ρ.im) :=
          mul_le_mul hNγ (by linarith) (by positivity) (by linarith)
        calc 8 * (N:ℝ) * (1 + ρ.im) * Real.exp (-(Real.log ρ.im) ^ 2 / 2) * H3Proof.K0
            = 8 * ((N:ℝ) * (1 + ρ.im)) * (Real.exp (-(Real.log ρ.im) ^ 2 / 2) * H3Proof.K0) := by
              ring
          _ ≤ 8 * (ρ.im * (2 * ρ.im)) * (Real.exp (-(Real.log ρ.im) ^ 2 / 2) * H3Proof.K0) := by
              gcongr
          _ = _ := by ring
      have h2 : C₁ * Kt ≤ C₁ * (16 * H3Proof.K0 * ε₂) := by
        apply mul_le_mul_of_nonneg_left _ hC₁0.le
        exact h1.trans (by gcongr)
      refine h2.trans ?_
      rw [hε₂]
      rw [show C₁ * (16 * H3Proof.K0 * (1 / (128 * (C₁ * H3Proof.K0 + 1)))) =
        (C₁ * H3Proof.K0) / (8 * (C₁ * H3Proof.K0 + 1)) by field_simp; ring]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hL : 1 / (2 * π) * ‖IL‖ ≤ C₁ * (Y ^ (1 / 2 - ρ.re) * J) + 1 / 8 := by
      have h1 : 1 / (2 * π) * ‖IL‖ ≤
          1 / (2 * π) * ((Real.exp (1/4) / η) * Y ^ (1 / 2 - ρ.re) * (J + Kt)) :=
        mul_le_mul_of_nonneg_left hleft (by positivity)
      have h2 : 1 / (2 * π) * ((Real.exp (1/4) / η) * Y ^ (1 / 2 - ρ.re) * (J + Kt)) =
          C₁ * (Y ^ (1 / 2 - ρ.re) * J) + Y ^ (1 / 2 - ρ.re) * (C₁ * Kt) := by
        rw [hC₁]; field_simp
      have h3 : Y ^ (1 / 2 - ρ.re) * (C₁ * Kt) ≤ 1 * (1 / 8) :=
        mul_le_mul hxl hKt (by positivity) zero_le_one
      linarith

    have htl8 : ‖tl‖ ≤ 1 / 8 := by
      refine htail.trans ?_
      rw [div_le_iff₀ hY0]; linarith

    have hmain : 1 / 2 ≤ ‖S'‖ + C₁ * (Y ^ (1 / 2 - ρ.re) * J) := by linarith
    have hsumc : ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y ^ (1 + η)⌋₊,
        2 * H3Proof.aco N n * (H3Proof.Vfun (n / Y) : ℂ) * (n : ℂ) ^ (-ρ) = 2 * S' := by
      rw [hS', mul_sum]
      refine sum_congr rfl fun n _ => ?_
      rw [hF]; ring
    have hJeq : (∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
        ‖riemannZeta (1 / 2 + Complex.I * t) *
          ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖) =
        J := rfl
    rw [hsumc, hJeq, norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num]
    have hP : 0 ≤ Y ^ (1 / 2 - ρ.re) * J := mul_nonneg hxl0 hJ0
    have hfin : (2 + 2 * C₁) * Y ^ (1 / 2 - ρ.re) * J =
        2 * (Y ^ (1 / 2 - ρ.re) * J) + 2 * (C₁ * (Y ^ (1 / 2 - ρ.re) * J)) := by ring
    rw [hfin]
    linarith
end

/-
# Huxley's large values theorem for Dirichlet polynomials

Proves OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R1_H1_R1.H2:
for 1-separated points W in [T, 2*T] where |sum_{M < n <= 2*M} a_n n^(-it)| >= V,
|W| <= C * (G * M / V^2 + T * (log(T + 2))^2 * (G^3 * M / V^6)).

Proof structure:
1. Entire regularization riemannZeta₀(s) = zeta(s) - 1/(s - 1), polynomial strip bound on
   0 <= Re(s) <= 2, and functional equation bound |riemannZeta₀(it)| <= C*(|t|+2)^(1/2)*log(|t|+2).
2. Gaussian Mellin kernel HKernel M tau with exact pole evaluation and holomorphic line shift
   from Re(w) = 2 to Re(w) = 0, giving |HKernel M tau| <= C*(M*exp(-tau^2) + (|tau|+2)^(1/2)*log(|tau|+2)).
3. Halasz duality on subintervals of length T0 and T0-subdivision of [T, 2*T].

Reuses Euler-Maclaurin and Stirling/chi bounds from merged R1.H1 (@jarrettbranch, @Oceanswave):
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/DensityHypothesis.guth_maynard_zero_density.R1.H1.lean
-/

-- Step DensityHypothesis.guth_maynard_zero_density.R1.H2.R1.H1.R1.H2: hypothesis H2 of reduction DensityHypothesis.guth_maynard_zero_density.R1.H2.R1.H1.R1
-- Credit: @ordinarybob

section FourthMoment
open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

namespace HuxleyRZ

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



end HuxleyRZ
end FourthMoment

namespace HuxleyLargeValues

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

/- ### 1. Gaussian Mellin Helpers & Entire Regularization of Zeta -/

lemma poly_mul_exp_neg_sq_le (A : ℝ) (_hA : 0 ≤ A) :
    ∃ K : ℝ, 0 < K ∧ ∀ y : ℝ, (1 + |y|) ^ A * rexp (-y ^ 2) ≤ K * rexp (-(1 / 2 : ℝ) * y ^ 2) := by
  set m : ℕ := ⌈A⌉₊
  have hAm : A ≤ (m : ℝ) := Nat.le_ceil A
  set α : ℝ := 1 / (2 * (m : ℝ) + 2)
  have hα_pos : 0 < α := by dsimp [α]; positivity
  refine ⟨(1 / α) ^ m * rexp 1, by positivity, fun y => ?_⟩
  have h1y_ge1 : 1 ≤ 1 + |y| := by linarith [abs_nonneg y]
  have hpow : (1 + |y|) ^ A ≤ (1 + |y|) ^ m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le h1y_ge1 hAm
  have hquad : 1 + |y| ≤ 2 + y ^ 2 := by
    have : 0 ≤ (|y| - 1) ^ 2 := sq_nonneg _
    have hsq : |y| ^ 2 = y ^ 2 := sq_abs y
    nlinarith
  have h2y_nn : 0 ≤ 2 + y ^ 2 := by positivity
  have hexp1 : α * (2 + y ^ 2) ≤ rexp (α * (2 + y ^ 2)) := by
    linarith [Real.add_one_le_exp (α * (2 + y ^ 2))]
  have hbase : 1 + |y| ≤ (1 / α) * rexp (α * (2 + y ^ 2)) := by
    calc 1 + |y| ≤ 2 + y ^ 2 := hquad
      _ = (1 / α) * (α * (2 + y ^ 2)) := by field_simp [hα_pos.ne']
      _ ≤ (1 / α) * rexp (α * (2 + y ^ 2)) := mul_le_mul_of_nonneg_left hexp1 (by positivity)
  have hpowm : (1 + |y|) ^ m ≤ (1 / α) ^ m * rexp ((m : ℝ) * α * (2 + y ^ 2)) := by
    calc (1 + |y|) ^ m ≤ ((1 / α) * rexp (α * (2 + y ^ 2))) ^ m :=
          pow_le_pow_left₀ (by positivity) hbase m
      _ = (1 / α) ^ m * (rexp (α * (2 + y ^ 2))) ^ m := mul_pow _ _ _
      _ = (1 / α) ^ m * rexp ((m : ℝ) * (α * (2 + y ^ 2))) := by rw [← Real.exp_nat_mul]
      _ = (1 / α) ^ m * rexp ((m : ℝ) * α * (2 + y ^ 2)) := by congr 2; ring
  have hmα_le : (m : ℝ) * α ≤ 1 / 2 := by
    dsimp [α]
    rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hexp_comb : rexp ((m : ℝ) * α * (2 + y ^ 2)) * rexp (-y ^ 2) ≤
      rexp 1 * rexp (-(1 / 2 : ℝ) * y ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
    nlinarith
  calc (1 + |y|) ^ A * rexp (-y ^ 2)
      ≤ (1 + |y|) ^ m * rexp (-y ^ 2) := mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ ≤ ((1 / α) ^ m * rexp ((m : ℝ) * α * (2 + y ^ 2))) * rexp (-y ^ 2) :=
        mul_le_mul_of_nonneg_right hpowm (Real.exp_pos _).le
    _ = (1 / α) ^ m * (rexp ((m : ℝ) * α * (2 + y ^ 2)) * rexp (-y ^ 2)) := by ring
    _ ≤ (1 / α) ^ m * (rexp 1 * rexp (-(1 / 2 : ℝ) * y ^ 2)) :=
        mul_le_mul_of_nonneg_left hexp_comb (by positivity)
    _ = (1 / α) ^ m * rexp 1 * rexp (-(1 / 2 : ℝ) * y ^ 2) := by ring

lemma tendsto_exp_neg_half_sq (l : Filter ℝ) (hl : Tendsto (fun T : ℝ => |T|) l atTop) :
    Tendsto (fun T : ℝ => rexp (-(1 / 2 : ℝ) * T ^ 2)) l (𝓝 0) := by
  have hsq : Tendsto (fun T : ℝ => (1 / 2 : ℝ) * T ^ 2) l atTop := by
    have habs2 : Tendsto (fun T : ℝ => |T| * |T|) l atTop := hl.atTop_mul_atTop₀ hl
    have hmul : Tendsto (fun T : ℝ => (1 / 2 : ℝ) * (|T| * |T|)) l atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) habs2
    refine hmul.congr fun T => ?_
    rw [← sq, sq_abs]
  have hneg : Tendsto (fun T : ℝ => -((1 / 2 : ℝ) * T ^ 2)) l atBot :=
    Filter.tendsto_neg_atTop_atBot.comp hsq
  exact (Real.tendsto_exp_atBot.comp hneg).congr fun T => by simp [neg_mul]

lemma exists_norm_zetaEntire_le_on_strip :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∀ s : ℂ, 0 ≤ s.re → s.re ≤ 2 →
      ‖riemannZeta₀ s‖ ≤ C * (1 + |s.im|) ^ A := by
  obtain ⟨C1, A1, hC1, hA1, hstrip⟩ := HuxleyRZ.exists_norm_riemannZeta_le_on_strip 0 2
  set K : Set ℂ := {z : ℂ | 0 ≤ z.re ∧ z.re ≤ 2 ∧ |z.im| ≤ 1}
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {z : ℂ | (0 : ℝ) ≤ z.re} := isClosed_le continuous_const Complex.continuous_re
    have h2 : IsClosed {z : ℂ | z.re ≤ (2 : ℝ)} := isClosed_le Complex.continuous_re continuous_const
    have h3 : IsClosed {z : ℂ | |z.im| ≤ (1 : ℝ)} := isClosed_le Complex.continuous_im.abs continuous_const
    exact h1.inter (h2.inter h3)
  have hK_bdd : Bornology.IsBounded K := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨3, fun z hz => ?_⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    have h := Complex.norm_le_abs_re_add_abs_im z
    rw [abs_of_nonneg hz.1] at h
    linarith [hz.2.1, hz.2.2]
  have hK_comp : IsCompact K := Metric.isCompact_of_isClosed_isBounded hK_closed hK_bdd
  obtain ⟨Mbox, hMbox⟩ := hK_comp.exists_bound_of_continuousOn differentiable_riemannZeta₀.continuous.continuousOn
  set C : ℝ := max (C1 + 1) (max Mbox 1)
  refine ⟨C, A1, by positivity, hA1, fun s hs0 hs2 => ?_⟩
  have hbase : 1 ≤ 1 + |s.im| := by linarith [abs_nonneg s.im]
  have hpow_ge1 : (1 : ℝ) ≤ (1 + |s.im|) ^ A1 := Real.one_le_rpow hbase hA1
  by_cases him : 1 ≤ |s.im|
  · have hs1 : s ≠ 1 := by
      intro h; rw [h, Complex.one_im, abs_zero] at him; linarith
    have hinv : ‖1 / (s - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one, div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))]
      have h1 := Complex.abs_im_le_norm (s - 1)
      simp only [Complex.sub_im, Complex.one_im, sub_zero] at h1
      linarith
    have hze : riemannZeta₀ s = riemannZeta s - 1 / (s - 1) := by rw [riemannZeta₀, if_neg hs1, one_div]
    rw [hze]
    have htri := norm_sub_le (riemannZeta s) (1 / (s - 1))
    have hz := hstrip s hs0 hs2 him
    have hC_ge : C1 + 1 ≤ C := le_max_left _ _
    have h1 : C1 * (1 + |s.im|) ^ A1 + 1 ≤ (C1 + 1) * (1 + |s.im|) ^ A1 := by nlinarith
    have h2 : (C1 + 1) * (1 + |s.im|) ^ A1 ≤ C * (1 + |s.im|) ^ A1 :=
      mul_le_mul_of_nonneg_right hC_ge (by positivity)
    linarith
  · push Not at him
    have hsK : s ∈ K := ⟨hs0, hs2, him.le⟩
    have hb := hMbox s hsK
    have hC_ge : Mbox ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    have hC_pos : 0 < C := by positivity
    calc ‖riemannZeta₀ s‖ ≤ Mbox := hb
      _ ≤ C := hC_ge
      _ = C * 1 := (mul_one C).symm
      _ ≤ C * (1 + |s.im|) ^ A1 := mul_le_mul_of_nonneg_left hpow_ge1 hC_pos.le

lemma norm_riemannZeta_one_sub_it_le {t : ℝ} (ht : 2 ≤ |t|) :
    ‖riemannZeta (1 - I * (t : ℂ))‖ ≤ 11 * Real.log (|t| + 2) := by
  set s : ℂ := 1 - I * (t : ℂ)
  set N : ℕ := ⌊|t|⌋₊
  have hN_ge2 : 2 ≤ N := Nat.le_floor (by norm_num; exact ht)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_le : (N : ℝ) ≤ |t| := Nat.floor_le (abs_nonneg t)
  have hN_gt : |t| < (N : ℝ) + 1 := Nat.lt_floor_add_one |t|
  have hs_re : s.re = 1 := by simp [s]
  have hs_im : s.im = -t := by simp [s]
  have hs1 : s ≠ 1 := by
    intro h; have := congrArg Complex.im h; rw [hs_im, Complex.one_im] at this
    have ht0 : t = 0 := by linarith
    rw [ht0, abs_zero] at ht; linarith
  have hem := RiemannZeta.norm_riemannZeta_sub_sum_le (N := N) (by omega) (by rw [hs_re]; norm_num) hs1
  rw [hs_re, sub_self, Real.rpow_zero] at hem
  have hsum_le : ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖ ≤ 1 + Real.log (|t| + 2) := by
    calc ‖∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖(n : ℂ) ^ (-s)‖ := norm_sum_le _ _
      _ = ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
          rw [Complex.norm_natCast_cpow_of_pos hn1, Complex.neg_re, hs_re,
            Real.rpow_neg_one, one_div]
      _ ≤ 1 + Real.log (N : ℝ) := by simpa [harmonic_eq_sum_Icc] using harmonic_le_one_add_log N
      _ ≤ 1 + Real.log (|t| + 2) := by
          gcongr; linarith
  have hinv_le : 1 / ‖s - 1‖ ≤ 1 := by
    have hnorm : ‖s - 1‖ = |t| := by
      rw [show s - 1 = -(I * (t : ℂ)) by dsimp [s]; ring, norm_neg, norm_mul,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    rw [hnorm, div_le_one (by linarith)]; linarith
  have hs_norm : ‖s‖ ≤ 3 * (N : ℝ) := by
    have h1 := Complex.norm_le_abs_re_add_abs_im s
    rw [hs_re, hs_im, abs_one, abs_neg] at h1
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
    linarith
  have hrem_le : ‖s‖ / 1 * (N : ℝ) ^ (-(1 : ℝ)) ≤ 3 := by
    rw [div_one, Real.rpow_neg_one, ← div_eq_mul_inv, div_le_iff₀ hN_pos]
    exact hs_norm
  have htri := norm_le_norm_sub_add (riemannZeta s) (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s))
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (|t| + 2) := by
    have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact h1.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  linarith

lemma exists_norm_zetaEntire_it_le :
    ∃ C0 : ℝ, 0 < C0 ∧ ∀ t : ℝ,
      ‖riemannZeta₀ (I * (t : ℂ))‖ ≤ C0 * (|t| + 2) ^ (1 / 2 : ℝ) * Real.log (|t| + 2) := by
  obtain ⟨Cχ, hCχ_pos, hχ⟩ := HuxleyRZ.exists_norm_chi_factor_le (B := 1) (by norm_num)
  have hcont_t : Continuous (fun t : ℝ => riemannZeta₀ (I * (t : ℂ))) :=
    differentiable_riemannZeta₀.continuous.comp (by fun_prop)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := (2 : ℝ))).exists_bound_of_continuousOn
    (f := fun t : ℝ => riemannZeta₀ (I * (t : ℂ))) hcont_t.continuousOn
  set C0 : ℝ := max (11 * Cχ + 2) (2 * max M0 1)
  refine ⟨C0, by positivity, fun t => ?_⟩
  have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (|t| + 2) := by
    have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    exact h1.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg t]))
  have hrpow_ge1 : (1 : ℝ) ≤ (|t| + 2) ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by linarith [abs_nonneg t]) (by norm_num)
  by_cases ht : 2 ≤ |t|
  · set w : ℂ := 1 - I * (t : ℂ)
    have hs_eq : I * (t : ℂ) = 1 - w := by dsimp [w]; ring
    have hw_not_neg : ∀ n : ℕ, w ≠ -n := fun n h => by
      have := congrArg Complex.re h
      simp only [w, Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.natCast_re] at this
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hw_ne1 : w ≠ 1 := fun h => by
      have := congrArg Complex.im h
      simp only [w, Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im] at this
      have ht0 : t = 0 := by linarith
      rw [ht0, abs_zero] at ht; linarith
    have hs_ne1 : I * (t : ℂ) ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this
    have hfe := riemannZeta_one_sub hw_not_neg hw_ne1
    rw [← hs_eq] at hfe
    have hw_re : w.re = 1 := by simp [w]
    have hw_im : |w.im| = |t| := by simp [w]
    have hχ_bd := hχ w (by rw [hw_re]; norm_num) (by rw [hw_re])
    rw [hw_re, hw_im] at hχ_bd
    have h12 : (1 + |t|) ^ ((1 : ℝ) - 1 / 2) ≤ (|t| + 2) ^ (1 / 2 : ℝ) := by
      rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have hζ_bd : ‖riemannZeta (I * (t : ℂ))‖ ≤
        (11 * Cχ) * (|t| + 2) ^ (1 / 2 : ℝ) * Real.log (|t| + 2) := by
      rw [hfe, norm_mul]
      have h1 := hχ_bd.trans (mul_le_mul_of_nonneg_left h12 hCχ_pos.le)
      have h2 := norm_riemannZeta_one_sub_it_le ht
      have hmul := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      linarith
    have hinv_le : ‖1 / (I * (t : ℂ) - 1)‖ ≤ 1 := by
      rw [norm_div, norm_one, div_le_one (norm_pos_iff.mpr (sub_ne_zero.mpr hs_ne1))]
      have h := Complex.abs_re_le_norm (I * (t : ℂ) - 1)
      have hre : (I * (t : ℂ) - 1).re = -1 := by simp
      rw [hre, abs_neg, abs_one] at h; exact h
    have hze : riemannZeta₀ (I * (t : ℂ)) =
        riemannZeta (I * (t : ℂ)) - 1 / (I * (t : ℂ) - 1) := by
      rw [riemannZeta₀, if_neg hs_ne1, one_div]
    rw [hze]
    have htri := norm_sub_le (riemannZeta (I * (t : ℂ))) (1 / (I * (t : ℂ) - 1))
    have h1_le : (1 : ℝ) ≤ 2 * (|t| + 2) ^ (1 / 2 : ℝ) * Real.log (|t| + 2) := by nlinarith
    have hC_ge : 11 * Cχ + 2 ≤ C0 := le_max_left _ _
    have hpos : 0 ≤ (|t| + 2) ^ (1 / 2 : ℝ) * Real.log (|t| + 2) :=
      mul_nonneg (by positivity) (by linarith)
    nlinarith
  · push Not at ht
    have ht_mem : t ∈ Set.Icc (-2 : ℝ) 2 := abs_le.mp ht.le
    have hb := hM0 t ht_mem
    have hC_ge : 2 * M0 ≤ C0 := by
      have : M0 ≤ max M0 1 := le_max_left _ _
      have : 2 * max M0 1 ≤ C0 := le_max_right _ _
      linarith
    have hhalf : (1 / 2 : ℝ) ≤ (|t| + 2) ^ (1 / 2 : ℝ) * Real.log (|t| + 2) := by nlinarith
    have hC0_pos : 0 < C0 := by positivity
    nlinarith

/- ### 2. Gaussian Weight, Halasz Kernel & Mellin Representation on Re(w) = 2 -/

noncomputable def wGauss (M n : ℕ) : ℝ :=
  if n = 0 then 0 else rexp (-(Real.log ((n : ℝ) / (M : ℝ))) ^ 2 / 4) / (2 * √π)

lemma wGauss_nonneg (M n : ℕ) : 0 ≤ wGauss M n := by
  unfold wGauss; split_ifs
  · exact le_rfl
  · positivity

lemma wGauss_ge_inv_six {M n : ℕ} (hM : 1 ≤ M) (hn : n ∈ Finset.Ioc M (2 * M)) :
    (1 / 6 : ℝ) ≤ wGauss M n := by
  simp only [Finset.mem_Ioc] at hn
  have hn0 : n ≠ 0 := by omega
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hrat_lo : (1 : ℝ) ≤ (n : ℝ) / (M : ℝ) := (one_le_div hM_pos).mpr (by exact_mod_cast hn.1.le)
  have hrat_hi : (n : ℝ) / (M : ℝ) ≤ 2 := (div_le_iff₀ hM_pos).mpr (by exact_mod_cast hn.2)
  have hlog_nn : 0 ≤ Real.log ((n : ℝ) / (M : ℝ)) := Real.log_nonneg hrat_lo
  have hlog_le : Real.log ((n : ℝ) / (M : ℝ)) ≤ 1 := by
    calc Real.log ((n : ℝ) / (M : ℝ)) ≤ Real.log 2 := Real.log_le_log (by positivity) hrat_hi
      _ ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hexp_ge : (3 / 4 : ℝ) ≤ rexp (-(Real.log ((n : ℝ) / (M : ℝ))) ^ 2 / 4) := by
    have hsq : -(1 / 4 : ℝ) ≤ -(Real.log ((n : ℝ) / (M : ℝ))) ^ 2 / 4 := by nlinarith
    have h1 : (3 / 4 : ℝ) ≤ rexp (-(1 / 4 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
    exact h1.trans (Real.exp_le_exp.mpr hsq)
  have hsqrt_pi_le : 2 * √π ≤ 4 := by
    have hpi4 : √π ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; linarith [Real.pi_lt_four]
    linarith
  unfold wGauss; rw [if_neg hn0]
  calc (1 / 6 : ℝ) ≤ (3 / 4 : ℝ) / 4 := by norm_num
    _ ≤ rexp (-(Real.log ((n : ℝ) / (M : ℝ))) ^ 2 / 4) / (2 * √π) :=
        div_le_div₀ (by positivity) hexp_ge (by positivity) hsqrt_pi_le

lemma wGauss_le_inv_sq {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) :
    wGauss M n ≤ (M : ℝ) ^ 2 * rexp 4 / (n : ℝ) ^ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi : (1 : ℝ) ≤ 2 * √π := by
    have : (1 : ℝ) ≤ √π := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.pi_gt_three]
    linarith
  unfold wGauss; rw [if_neg (by omega)]
  have hdiv : rexp (-(Real.log ((n : ℝ) / (M : ℝ))) ^ 2 / 4) / (2 * √π) ≤
      rexp (-(Real.log ((n : ℝ) / (M : ℝ))) ^ 2 / 4) :=
    div_le_self (Real.exp_pos _).le hpi
  refine hdiv.trans ?_
  set L := Real.log ((n : ℝ) / (M : ℝ))
  have hexp_le : rexp (-L ^ 2 / 4) ≤ rexp (4 - 2 * L) := by
    apply Real.exp_le_exp.mpr; nlinarith [sq_nonneg (L - 4)]
  refine hexp_le.trans_eq ?_
  rw [Real.exp_sub, show (2 * L : ℝ) = Real.log (((n : ℝ) / (M : ℝ)) ^ 2) by
    rw [Real.log_pow]; ring, Real.exp_log (by positivity), div_pow]
  field_simp [hM_pos.ne', hn_pos.ne']

lemma summable_wGauss_mul (M : ℕ) (hM : 1 ≤ M) (τ : ℝ) :
    Summable (fun n : ℕ => ((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (τ : ℂ)))) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => ((M : ℝ) ^ 2 * rexp 4) * (n : ℝ) ^ (-(2 : ℝ)))
    ((Real.summable_nat_rpow.mpr (by norm_num : (-(2 : ℝ)) < -1)).mul_left _) ?_
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [wGauss]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wGauss_nonneg M n),
      Complex.norm_natCast_cpow_of_pos hn]
    have hre : (-(I * (τ : ℂ))).re = 0 := by simp
    rw [hre, Real.rpow_zero, mul_one]
    exact (wGauss_le_inv_sq hM hn).trans_eq (by rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two, div_eq_mul_inv])

noncomputable def HKernel (M : ℕ) (τ : ℝ) : ℂ :=
  ∑' n : ℕ, ((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (τ : ℂ)))

lemma wGauss_term_mellin {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) (τ : ℝ) :
    ((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (τ : ℂ))) =
      (1 / (2 * (π : ℂ))) *
        ∫ v : ℝ, (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ))) *
          (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
          cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
  set L : ℝ := Real.log ((n : ℝ) / (M : ℝ))
  have hL : (L : ℂ) = Complex.log (n : ℂ) - Complex.log (M : ℂ) := by
    dsimp [L]
    rw [Real.log_div hn_pos.ne' hM_pos.ne', Complex.ofReal_sub,
      ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
      Complex.ofReal_log hn_pos.le, Complex.ofReal_log hM_pos.le]
  have hpoint : ∀ v : ℝ,
      (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ))) *
        (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
        cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2) =
      (n : ℂ) ^ (-(I * (τ : ℂ))) *
        cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2 - ((2 : ℂ) + (v : ℂ) * I) * (L : ℂ)) := by
    intro v
    rw [show -((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ)) =
        -(I * (τ : ℂ)) + -((2 : ℂ) + (v : ℂ) * I) by ring,
      Complex.cpow_add _ _ hn_ne]
    simp only [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hM_ne]
    rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add, hL]
    congr 2; ring
  simp_rw [hpoint]
  have hgl := H3Proof.gauss_line 2 L
  push_cast at hgl
  rw [integral_const_mul, hgl]
  unfold wGauss; rw [if_neg (by omega)]
  have hsq_ne : (√π : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq_mul : (√π : ℂ) * (√π : ℂ) = (π : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  rw [Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [← hsq_mul]; push_cast; field_simp [hsq_ne]; dsimp only [L]; ring

lemma HKernel_eq_integral_re2 {M : ℕ} (hM : 1 ≤ M) (τ : ℝ) :
    HKernel M τ =
      (1 / (2 * (π : ℂ))) *
        ∫ v : ℝ, riemannZeta ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ)) *
          (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
          cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  set φ : ℝ → ℂ := fun v =>
    (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) * cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2)
  have hφ_cont : Continuous φ := by
    have hl : Continuous (fun v : ℝ => (2 : ℂ) + (v : ℂ) * I) := by fun_prop
    exact (hl.const_cpow (Or.inl hM_ne)).mul (Complex.continuous_exp.comp (hl.pow 2))
  have hφ_norm : ∀ v : ℝ, ‖φ v‖ = (M : ℝ) ^ 2 * rexp 4 * rexp (-v ^ 2) := by
    intro v; dsimp [φ]
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hM, H3Proof.norm_cexp_sq]
    have hr : ((2 : ℂ) + (v : ℂ) * I).re = 2 := by simp
    have hi : ((2 : ℂ) + (v : ℂ) * I).im = v := by simp
    rw [hr, hi, Real.rpow_two, show (2 : ℝ) ^ 2 - v ^ 2 = 4 + (-v ^ 2) by ring, Real.exp_add]; ring
  have hφ_int : Integrable φ := by
    have hdom : Integrable (fun v : ℝ => (M : ℝ) ^ 2 * rexp 4 * rexp (-v ^ 2)) := by
      simpa using (integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos).const_mul ((M : ℝ) ^ 2 * rexp 4)
    exact hdom.mono' hφ_cont.aestronglyMeasurable (Eventually.of_forall fun v => le_of_eq (hφ_norm v))
  set fn : ℕ → ℝ → ℂ := fun n v =>
    if n = 0 then 0 else (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ))) * φ v
  have hfn_norm : ∀ n v, ‖fn n v‖ = (if n = 0 then 0 else (n : ℝ) ^ (-(2 : ℝ))) * ‖φ v‖ := by
    intro n v; dsimp [fn]; split_ifs with h0
    · simp
    · have hn : 0 < n := Nat.pos_of_ne_zero h0
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn]
      have hre : (-((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ))).re = -2 := by simp
      rw [hre]
  have hfn_int : ∀ n, Integrable (fn n) := by
    intro n; by_cases h0 : n = 0
    · have : fn n = 0 := by ext v; simp [fn, h0]
      rw [this]; exact integrable_zero _ _ _
    · have hcont : Continuous (fn n) := by
        have hEq : fn n = fun v : ℝ => (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ))) * φ v := by
          ext v; simp [fn, h0]
        rw [hEq]
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h0
        have hl : Continuous (fun v : ℝ => -((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ))) := by fun_prop
        exact (hl.const_cpow (Or.inl hn_ne)).mul hφ_cont
      exact (hφ_int.norm.const_mul ((n : ℝ) ^ (-(2 : ℝ)))).mono' hcont.aestronglyMeasurable
        (Eventually.of_forall fun v => by rw [hfn_norm, if_neg h0])
  have hsumm_int : Summable (fun n => ∫ v : ℝ, ‖fn n v‖) := by
    have hrew : (fun n : ℕ => ∫ v : ℝ, ‖fn n v‖) =
        fun n : ℕ => (if n = 0 then 0 else (n : ℝ) ^ (-(2 : ℝ))) * ∫ v : ℝ, ‖φ v‖ := by
      ext n; simp_rw [hfn_norm]; exact integral_const_mul _ _
    rw [hrew]
    refine Summable.mul_right _ ?_
    refine Summable.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => ?_)
      (Real.summable_nat_rpow.mpr (by norm_num : (-(2 : ℝ)) < -1))
    split_ifs <;> [positivity; exact le_rfl]
  have hpt : ∀ v : ℝ, riemannZeta ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ)) * φ v =
      ∑' n : ℕ, fn n v := by
    intro v
    have hre : 1 < ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ)).re := by simp
    rw [← LSeries_one_eq_riemannZeta hre]; unfold LSeries; rw [← tsum_mul_right]
    refine tsum_congr fun n => ?_
    dsimp [fn]; rcases eq_or_ne n 0 with rfl | h0
    · simp [LSeries.term]
    · simp only [LSeries.term, h0, ↓reduceIte, Pi.one_apply, div_eq_mul_inv, one_mul, ← Complex.cpow_neg]
  have hswap : ∫ v : ℝ, riemannZeta ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ)) * φ v =
      ∑' n : ℕ, ∫ v : ℝ, fn n v := by
    simp_rw [hpt]
    refine MeasureTheory.integral_tsum (fun n => (hfn_int n).aestronglyMeasurable) ?_
    have heq : (∑' n : ℕ, ∫⁻ v : ℝ, ‖fn n v‖ₑ) = ENNReal.ofReal (∑' n : ℕ, ∫ v : ℝ, ‖fn n v‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) hsumm_int]
      exact tsum_congr fun n => (ofReal_integral_norm_eq_lintegral_enorm (hfn_int n)).symm
    rw [heq]; exact ENNReal.ofReal_ne_top
  have hstep : ∀ n : ℕ,
      ((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(I * (τ : ℂ))) =
        (1 / (2 * (π : ℂ))) * ∫ v : ℝ, fn n v := by
    intro n; rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [wGauss, fn]
    · have hne : n ≠ 0 := by omega
      have hfn_eq : fn n = fun v : ℝ =>
          (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ))) *
            (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
            cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2) := by
        ext v; dsimp [fn, φ]; rw [if_neg hne]; ring
      rw [hfn_eq]; exact wGauss_term_mellin hM hn τ
  unfold HKernel; simp_rw [hstep]; rw [tsum_mul_left, ← hswap]
  congr 1; refine integral_congr_ae (Eventually.of_forall fun v => ?_); dsimp [φ]; ring

/- ### 3. Exact Bound on the Pole Integral -/

lemma norm_pole_integral_le {M : ℕ} (hM : 1 ≤ M) (τ : ℝ) :
    ‖(1 / (2 * (π : ℂ))) *
      ∫ v : ℝ, (1 / ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1)) *
        (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
        cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2)‖ ≤
      rexp 1 * (M : ℝ) * rexp (-τ ^ 2) + 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  set α : ℂ := (1 : ℂ) - I * (τ : ℂ)
  have hstep1 : ∀ v : ℝ,
      (1 / ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1)) *
        (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
        cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2) =
      ∫ u : ℝ in Set.Ioi 0,
        cexp (α * (u : ℂ)) *
          cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2 -
            ((2 : ℂ) + (v : ℂ) * I) * (((u - Real.log (M : ℝ) : ℝ) : ℂ))) := by
    intro v
    have hre : 0 < ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1).re := by simp
    rw [← H3Proof.inv_eq_laplace hre, mul_assoc, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [Complex.cpow_def_of_ne_zero hM_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hM_pos.le, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; dsimp [α]; push_cast; ring
  simp_rw [hstep1]
  have hjoint : Integrable
      (fun p : ℝ × ℝ => cexp (α * (p.2 : ℂ)) *
        cexp (((2 : ℂ) + (p.1 : ℂ) * I) ^ 2 -
          ((2 : ℂ) + (p.1 : ℂ) * I) * (((p.2 - Real.log (M : ℝ) : ℝ) : ℂ))))
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hf : Integrable (fun v : ℝ => ((M : ℝ) ^ 2 * rexp 4) * rexp (-v ^ 2)) volume := by
      simpa using (integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos).const_mul ((M : ℝ) ^ 2 * rexp 4)
    have hg : Integrable (fun u : ℝ => rexp (-u)) (volume.restrict (Set.Ioi (0 : ℝ))) :=
      (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).congr
        (Eventually.of_forall fun u => by dsimp only; rw [neg_one_mul])
    refine (hf.mul_prod hg).mono' (by fun_prop) (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
    have hre1 : (α * (p.2 : ℂ)).re = p.2 := by simp [α]
    have hre2 : (((2 : ℂ) + (p.1 : ℂ) * I) ^ 2 -
        ((2 : ℂ) + (p.1 : ℂ) * I) * (((p.2 - Real.log (M : ℝ) : ℝ) : ℂ))).re =
        4 - p.1 ^ 2 - 2 * (p.2 - Real.log (M : ℝ)) := by
      set r : ℝ := p.2 - Real.log (M : ℝ)
      simp only [sq, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
        Complex.re_ofNat, Complex.im_ofNat]; ring
    rw [hre1, hre2]
    have hlogM : (M : ℝ) ^ 2 = rexp (2 * Real.log (M : ℝ)) := by
      rw [show (2 * Real.log (M : ℝ) : ℝ) = Real.log ((M : ℝ) ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log (by positivity)]
    exact le_of_eq (by rw [hlogM, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring)
  rw [integral_integral_swap hjoint]
  have hinner : ∀ u : ℝ,
      ∫ v : ℝ, cexp (α * (u : ℂ)) *
        cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2 -
          ((2 : ℂ) + (v : ℂ) * I) * (((u - Real.log (M : ℝ) : ℝ) : ℂ))) =
      (√π : ℂ) *
        (cexp (α * (u : ℂ)) * cexp (-(((u - Real.log (M : ℝ) : ℝ) : ℂ)) ^ 2 / 4)) := by
    intro u
    have hgl := H3Proof.gauss_line 2 (u - Real.log (M : ℝ))
    rw [Complex.ofReal_ofNat] at hgl
    rw [integral_const_mul, hgl]; ring
  simp_rw [hinner]
  rw [integral_const_mul]
  set g : ℝ → ℂ := fun y => cexp (α * (y : ℂ) - (y : ℂ) ^ 2 / 4)
  have hshift : ∫ u : ℝ in Set.Ioi 0,
      cexp (α * (u : ℂ)) * cexp (-(((u - Real.log (M : ℝ) : ℝ) : ℂ)) ^ 2 / 4) =
      cexp (α * (Real.log (M : ℝ) : ℂ)) * ∫ y : ℝ in Set.Ioi (-Real.log (M : ℝ)), g y := by
    have hrew : ∀ u : ℝ,
        cexp (α * (u : ℂ)) * cexp (-(((u - Real.log (M : ℝ) : ℝ) : ℂ)) ^ 2 / 4) =
        cexp (α * (Real.log (M : ℝ) : ℂ)) * g (u - Real.log (M : ℝ)) := by
      intro u; dsimp [g]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    simp_rw [hrew]; rw [integral_const_mul]; congr 1
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (μ := volume) (fun y => (Set.Ioi (-Real.log (M : ℝ))).indicator g y)
        (-Real.log (M : ℝ))]
    congr 1; ext u; by_cases hu : 0 < u
    · rw [Set.indicator_of_mem (show u ∈ Set.Ioi (0 : ℝ) from hu),
        Set.indicator_of_mem (show u + -Real.log (M : ℝ) ∈ Set.Ioi (-Real.log (M : ℝ)) by simp [hu]),
        sub_eq_add_neg]
    · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu),
        Set.indicator_of_notMem (show u + -Real.log (M : ℝ) ∉ Set.Ioi (-Real.log (M : ℝ)) by simpa using hu)]
  rw [hshift]
  have hg_norm : ∀ y : ℝ, ‖g y‖ = rexp (y - y ^ 2 / 4) := by
    intro y; dsimp [g]; rw [Complex.norm_exp]; congr 1
    have h1 : (α * (y : ℂ)).re = y := by simp [α]
    have h2 : ((y : ℂ) ^ 2 / 4).re = y ^ 2 / 4 := by
      rw [← Complex.ofReal_pow, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div,
        Complex.ofReal_re]
    rw [Complex.sub_re, h1, h2]
  have hg_int : Integrable g := by
    have hdom : Integrable (fun y : ℝ => rexp 2 * rexp (-(1 / 8 : ℝ) * y ^ 2)) :=
      (integrable_exp_neg_mul_sq (b := (1 / 8 : ℝ)) (by norm_num)).const_mul (rexp 2)
    refine hdom.mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [hg_norm, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (y - 4)])
  have hsplit : ∫ y : ℝ in Set.Ioi (-Real.log (M : ℝ)), g y =
      (∫ y : ℝ, g y) - ∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), g y :=
    eq_sub_of_add_eq' (intervalIntegral.integral_Iic_add_Ioi (b := -Real.log (M : ℝ))
      hg_int.integrableOn hg_int.integrableOn)
  have hfull : ∫ y : ℝ, g y = (2 * √π : ℂ) * cexp (α ^ 2) := by
    have hrew : g = fun y : ℝ => cexp ((-(1 / 4 : ℂ)) * (y : ℂ) ^ 2 + α * (y : ℂ) + 0) := by
      ext y; dsimp [g]; congr 1; ring
    rw [hrew, integral_cexp_quadratic (by norm_num : (-(1 / 4 : ℂ)).re < 0)]
    have hsq : ((π : ℂ) / -(-(1 / 4 : ℂ))) ^ (1 / 2 : ℂ) = (2 * √π : ℂ) := by
      have h4pi : (4 * π : ℝ) ^ (1 / 2 : ℝ) = 2 * √π := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
        have h4 : √4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4]
      rw [neg_neg, show (π : ℂ) / (1 / 4 : ℂ) = (((4 * π : ℝ) : ℂ)) by push_cast; ring,
        show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity), h4pi]
      push_cast; ring
    rw [hsq]; congr 1; congr 1; ring
  have htail : ‖∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), g y‖ ≤ (1 / (M : ℝ)) * (2 * √π) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom_int : Integrable (fun y : ℝ => (1 / (M : ℝ)) * rexp (-y ^ 2 / 4)) :=
      H3Proof.integrable_gauss4.const_mul (1 / (M : ℝ))
    have hmono : ∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), ‖g y‖ ≤
        ∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), (1 / (M : ℝ)) * rexp (-y ^ 2 / 4) := by
      refine setIntegral_mono_on hg_int.norm.integrableOn hdom_int.integrableOn measurableSet_Iic
        fun y hy => ?_
      rw [hg_norm, show y - y ^ 2 / 4 = y + (-y ^ 2 / 4) by ring, Real.exp_add]
      have hy_le : y ≤ -Real.log (M : ℝ) := hy
      have hexp_y : rexp y ≤ 1 / (M : ℝ) := by
        calc rexp y ≤ rexp (-Real.log (M : ℝ)) := Real.exp_le_exp.mpr hy_le
          _ = 1 / (M : ℝ) := by rw [Real.exp_neg, Real.exp_log hM_pos, one_div]
      exact mul_le_mul_of_nonneg_right hexp_y (Real.exp_pos _).le
    refine hmono.trans ?_
    calc ∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), (1 / (M : ℝ)) * rexp (-y ^ 2 / 4)
        ≤ ∫ y : ℝ, (1 / (M : ℝ)) * rexp (-y ^ 2 / 4) :=
          setIntegral_le_integral hdom_int (Eventually.of_forall fun y => by positivity)
      _ = (1 / (M : ℝ)) * (2 * √π) := by rw [integral_const_mul, H3Proof.integral_gauss4]
  have hM_norm : ‖cexp (α * (Real.log (M : ℝ) : ℂ))‖ = (M : ℝ) := by
    rw [Complex.norm_exp]
    have hre : (α * (Real.log (M : ℝ) : ℂ)).re = Real.log (M : ℝ) := by
      set r : ℝ := Real.log (M : ℝ)
      simp only [α, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im]; ring
    rw [hre, Real.exp_log hM_pos]
  have hα2_norm : ‖cexp (α ^ 2)‖ = rexp 1 * rexp (-τ ^ 2) := by
    rw [Complex.norm_exp]
    have hre : (α ^ 2).re = 1 + (-τ ^ 2) := by dsimp [α]; simp [sq, Complex.mul_re]; ring
    rw [hre, Real.exp_add]
  have hpref : ‖(1 / (2 * (π : ℂ))) * ((√π : ℂ) *
      cexp (α * (Real.log (M : ℝ) : ℂ)))‖ = (M : ℝ) / (2 * √π) := by
    rw [norm_mul, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos), hM_norm]
    have hsq_pos : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
    have hsq2 : √π * √π = π := Real.mul_self_sqrt Real.pi_pos.le
    field_simp [Real.pi_pos.ne', hsq_pos.ne']; linarith
  have hrearr : (1 / (2 * (π : ℂ))) *
      ((√π : ℂ) *
        (cexp (α * (Real.log (M : ℝ) : ℂ)) * ∫ y : ℝ in Set.Ioi (-Real.log (M : ℝ)), g y)) =
      ((1 / (2 * (π : ℂ))) * ((√π : ℂ) *
        cexp (α * (Real.log (M : ℝ) : ℂ)))) *
      ∫ y : ℝ in Set.Ioi (-Real.log (M : ℝ)), g y := by ring
  rw [hrearr, norm_mul, hpref, hsplit]
  have htri : ‖(∫ y : ℝ, g y) - ∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), g y‖ ≤
      (2 * √π) * (rexp 1 * rexp (-τ ^ 2)) +
      (1 / (M : ℝ)) * (2 * √π) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ htail)
    rw [hfull, norm_mul, hα2_norm]
    have h2sq : ‖(2 * √π : ℂ)‖ = 2 * √π := by
      rw [show (2 * √π : ℂ) = ((2 * √π : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [h2sq]
  have hsq_pos : 0 < √π := Real.sqrt_pos.mpr Real.pi_pos
  calc (M : ℝ) / (2 * √π) *
        ‖(∫ y : ℝ, g y) - ∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), g y‖
      ≤ (M : ℝ) / (2 * √π) *
        ((2 * √π) * (rexp 1 * rexp (-τ ^ 2)) +
          (1 / (M : ℝ)) * (2 * √π)) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = rexp 1 * (M : ℝ) * rexp (-τ ^ 2) + 1 := by field_simp [hM_pos.ne', hsq_pos.ne']

/- ### 4. Holomorphic Line Shift Re(w) = 2 -> Re(w) = 0 & Reflection Kernel Bound -/

lemma shift_line_holomorphic (f : ℂ → ℂ) (xl xr : ℝ) (hlr : xl ≤ xr)
    (hdiff : ∀ w : ℂ, xl ≤ w.re → w.re ≤ xr → DifferentiableAt ℂ f w)
    (hR : Integrable (fun v : ℝ => f ((xr : ℂ) + (v : ℂ) * I)))
    (hL : Integrable (fun v : ℝ => f ((xl : ℂ) + (v : ℂ) * I)))
    (htop : Tendsto (fun T : ℝ => ∫ x in xl..xr, f ((x : ℂ) + (T : ℂ) * I)) atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ => ∫ x in xl..xr, f ((x : ℂ) + (T : ℂ) * I)) atBot (𝓝 0)) :
    ∫ v : ℝ, f ((xr : ℂ) + (v : ℂ) * I) = ∫ v : ℝ, f ((xl : ℂ) + (v : ℂ) * I) := by
  set D : ℝ → ℂ := fun y => f ((xr : ℂ) + (y : ℂ) * I) - f ((xl : ℂ) + (y : ℂ) * I)
  have hDi : Integrable D := hR.sub hL
  have hrect : ∀ T : ℝ, 0 ≤ T →
      I * ∫ y in (-T)..T, D y =
        (∫ x in xl..xr, f ((x : ℂ) + (T : ℂ) * I)) -
          ∫ x in xl..xr, f ((x : ℂ) + ((-T : ℝ) : ℂ) * I) := by
    intro T hT
    have hC := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f ⟨xl, -T⟩ ⟨xr, T⟩
      (fun w hw => by
        have h1 : w.re ∈ Set.uIcc xl xr := hw.1
        rw [Set.uIcc_of_le hlr] at h1
        exact (hdiff w h1.1 h1.2).differentiableWithinAt)
    dsimp only at hC
    rw [intervalIntegral.integral_sub hR.intervalIntegrable hL.intervalIntegrable]
    rw [smul_eq_mul, smul_eq_mul] at hC
    linear_combination hC
  have h1 : Tendsto (fun T : ℝ => I * ∫ y in (-T)..T, D y) atTop
      (𝓝 (I * ∫ v : ℝ, D v)) :=
    (intervalIntegral_tendsto_integral hDi tendsto_neg_atTop_atBot tendsto_id).const_mul I
  have h2 : Tendsto (fun T : ℝ => I * ∫ y in (-T)..T, D y) atTop (𝓝 (0 - 0)) := by
    refine (htop.sub (hbot.comp tendsto_neg_atTop_atBot)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact (hrect T hT).symm
  have hzero : I * ∫ v : ℝ, D v = 0 := by simpa using tendsto_nhds_unique h1 h2
  have hDz : ∫ v : ℝ, D v = 0 := (mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero
  rw [integral_sub hR hL] at hDz
  exact sub_eq_zero.mp hDz

theorem HKernel_reflection_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (τ : ℝ), 1 ≤ M →
      ‖HKernel M τ‖ ≤
        C * ((M : ℝ) * rexp (-τ ^ 2) + (|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)) := by
  obtain ⟨C0, hC0_pos, hC0⟩ := exists_norm_zetaEntire_it_le
  obtain ⟨Cst, Ast, hCst_pos, hAst_nn, hst⟩ := exists_norm_zetaEntire_le_on_strip
  obtain ⟨Kp, hKp_pos, hKp⟩ := poly_mul_exp_neg_sq_le Ast hAst_nn
  have hv_int : Integrable (fun v : ℝ => (|v| + 2) ^ 2 * rexp (-v ^ 2)) := by
    have h0 : Integrable (fun v : ℝ => rexp (-v ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos
    have h1 : Integrable (fun v : ℝ => |v| * rexp (-v ^ 2)) := by
      refine (integrable_mul_exp_neg_mul_sq (b := (1 : ℝ)) one_pos).norm.congr (Eventually.of_forall fun v => ?_)
      simp [norm_mul, abs_of_pos (Real.exp_pos _)]
    have h2 : Integrable (fun v : ℝ => v ^ 2 * rexp (-v ^ 2)) := by
      have hdom : Integrable (fun v : ℝ => 4 * rexp (-(1 / 2 : ℝ) * v ^ 2)) :=
        (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).const_mul 4
      refine hdom.mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hexp : (1 / 2 : ℝ) * v ^ 2 ≤ rexp ((1 / 2 : ℝ) * v ^ 2) := by
        linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * v ^ 2)]
      have hsplit : rexp (-v ^ 2) = rexp (-(1 / 2 : ℝ) * v ^ 2) * rexp (-(1 / 2 : ℝ) * v ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have hprod : v ^ 2 * rexp (-(1 / 2 : ℝ) * v ^ 2) ≤ 2 := by
        have h1 : (1 / 2 : ℝ) * v ^ 2 * rexp (-(1 / 2 : ℝ) * v ^ 2) ≤ 1 := by
          rw [show -(1 / 2 : ℝ) * v ^ 2 = -((1 / 2 : ℝ) * v ^ 2) by ring, Real.exp_neg,
            ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          exact hexp
        linarith
      nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * v ^ 2)]
    refine ((h2.add (h1.const_mul 4)).add (h0.const_mul 4)).congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.add_apply]; rw [← sq_abs v]; ring
  set J : ℝ := ∫ v : ℝ, (|v| + 2) ^ 2 * rexp (-v ^ 2)
  have hJ_nn : 0 ≤ J := integral_nonneg fun v => by positivity
  set C : ℝ := max (rexp 1 + 1) (2 + 3 * C0 * J + 1)
  refine ⟨C, by positivity, fun M τ hM => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  rw [HKernel_eq_integral_re2 hM τ]
  set F : ℂ → ℂ := fun w =>
    riemannZeta₀ (w + I * (τ : ℂ)) * (M : ℂ) ^ w * cexp (w ^ 2)
  set P : ℝ → ℂ := fun v =>
    (1 / ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1)) *
      (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
      cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2)
  have hsplit_fn : ∀ v : ℝ,
      riemannZeta ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ)) *
        (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
        cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2) =
      P v + F ((2 : ℂ) + (v : ℂ) * I) := by
    intro v
    have hne1 : (2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this
    have hze : riemannZeta₀ ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ)) =
        riemannZeta ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ)) -
          1 / ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1) := by
      rw [riemannZeta₀, if_neg hne1, one_div]
    dsimp [P, F]; rw [hze]; ring
  have hP_int : Integrable P := by
    have hcont : Continuous P := by
      have hl : Continuous (fun v : ℝ => (2 : ℂ) + (v : ℂ) * I) := by fun_prop
      have hden : ∀ v : ℝ, (2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1 ≠ 0 := by
        intro v h; have := congrArg Complex.re h; simp at this; norm_num at this
      exact ((continuous_const.div (by fun_prop) hden).mul
        (hl.const_cpow (Or.inl hM_ne))).mul (Complex.continuous_exp.comp (hl.pow 2))
    have hdom : Integrable (fun v : ℝ => (M : ℝ) ^ 2 * rexp 4 * rexp (-v ^ 2)) := by
      simpa using (integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos).const_mul ((M : ℝ) ^ 2 * rexp 4)
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    dsimp [P]
    rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hM, H3Proof.norm_cexp_sq]
    have hge1 : (1 : ℝ) ≤ ‖(2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1‖ := by
      have := Complex.abs_re_le_norm ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1)
      have hr : ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1).re = 1 := by simp; norm_num
      rw [hr, abs_one] at this; exact this
    have hdiv1 : 1 / ‖(2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) - 1‖ ≤ 1 :=
      (div_le_one (by linarith)).mpr hge1
    have hr : ((2 : ℂ) + (v : ℂ) * I).re = 2 := by simp
    have hi : ((2 : ℂ) + (v : ℂ) * I).im = v := by simp
    rw [hr, hi, Real.rpow_two, show (2 : ℝ) ^ 2 - v ^ 2 = 4 + (-v ^ 2) by ring, Real.exp_add]
    have hnn : 0 ≤ (M : ℝ) ^ 2 * (rexp 4 * rexp (-v ^ 2)) := by positivity
    nlinarith
  have hF_diff : ∀ w : ℂ, 0 ≤ w.re → w.re ≤ 2 → DifferentiableAt ℂ F w := by
    intro w _ _
    have h1 : DifferentiableAt ℂ (fun z : ℂ => riemannZeta₀ (z + I * (τ : ℂ))) w :=
      DifferentiableAt.comp (g := riemannZeta₀) w (differentiable_riemannZeta₀ _)
        (differentiableAt_id.add (differentiableAt_const _))
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (M : ℂ) ^ z) w :=
      differentiableAt_id.const_cpow (Or.inl hM_ne)
    have h3 : DifferentiableAt ℂ (fun z : ℂ => cexp (z ^ 2)) w :=
      Complex.differentiableAt_exp.comp w (differentiableAt_id.pow 2)
    exact (h1.mul h2).mul h3
  set Cfac : ℝ := Cst * (1 + |τ|) ^ Ast * (M : ℝ) ^ 2 * rexp 4 * Kp
  have hF_strip : ∀ x y : ℝ, 0 ≤ x → x ≤ 2 →
      ‖F ((x : ℂ) + (y : ℂ) * I)‖ ≤ Cfac * rexp (-(1 / 2 : ℝ) * y ^ 2) := by
    intro x y hx0 hx2
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hM, H3Proof.norm_cexp_sq]
    have hre : ((x : ℂ) + (y : ℂ) * I).re = x := by simp
    have him : ((x : ℂ) + (y : ℂ) * I).im = y := by simp
    rw [hre, him]
    have hsre : (((x : ℂ) + (y : ℂ) * I) + I * (τ : ℂ)).re = x := by simp
    have hsim : (((x : ℂ) + (y : ℂ) * I) + I * (τ : ℂ)).im = y + τ := by simp
    have hz := hst ((x : ℂ) + (y : ℂ) * I + I * (τ : ℂ)) (by rwa [hsre]) (by rwa [hsre])
    rw [hsim] at hz
    have hfac : 1 + |y + τ| ≤ (1 + |τ|) * (1 + |y|) := by
      have := abs_add_le y τ; nlinarith [abs_nonneg τ, abs_nonneg y]
    have hpow_fac : (1 + |y + τ|) ^ Ast ≤ (1 + |τ|) ^ Ast * (1 + |y|) ^ Ast := by
      calc (1 + |y + τ|) ^ Ast ≤ ((1 + |τ|) * (1 + |y|)) ^ Ast :=
            Real.rpow_le_rpow (by positivity) hfac hAst_nn
        _ = (1 + |τ|) ^ Ast * (1 + |y|) ^ Ast := Real.mul_rpow (by positivity) (by positivity)
    have hMx : (M : ℝ) ^ x ≤ (M : ℝ) ^ 2 := by
      rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) hx2
    have hexp : rexp (x ^ 2 - y ^ 2) ≤ rexp 4 * rexp (-y ^ 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
    have hk := hKp y
    calc ‖riemannZeta₀ ((x : ℂ) + (y : ℂ) * I + I * (τ : ℂ))‖ *
          (M : ℝ) ^ x * rexp (x ^ 2 - y ^ 2)
        ≤ (Cst * ((1 + |τ|) ^ Ast * (1 + |y|) ^ Ast)) * (M : ℝ) ^ 2 * (rexp 4 * rexp (-y ^ 2)) := by
          gcongr; exact hz.trans (mul_le_mul_of_nonneg_left hpow_fac hCst_pos.le)
      _ = (Cst * (1 + |τ|) ^ Ast * (M : ℝ) ^ 2 * rexp 4) * ((1 + |y|) ^ Ast * rexp (-y ^ 2)) := by ring
      _ ≤ (Cst * (1 + |τ|) ^ Ast * (M : ℝ) ^ 2 * rexp 4) * (Kp * rexp (-(1 / 2 : ℝ) * y ^ 2)) :=
          mul_le_mul_of_nonneg_left hk (by positivity)
      _ = Cfac * rexp (-(1 / 2 : ℝ) * y ^ 2) := by dsimp [Cfac]; ring
  have hF_line_int : ∀ x : ℝ, 0 ≤ x → x ≤ 2 →
      Integrable (fun v : ℝ => F ((x : ℂ) + (v : ℂ) * I)) := by
    intro x hx0 hx2
    have hcont : Continuous (fun v : ℝ => F ((x : ℂ) + (v : ℂ) * I)) :=
      continuous_iff_continuousAt.mpr fun v =>
        ContinuousAt.comp (g := F) (f := fun u : ℝ => (x : ℂ) + (u : ℂ) * I)
          (hF_diff ((x : ℂ) + (v : ℂ) * I) (by simp; exact hx0) (by simp; exact hx2)).continuousAt
          (by fun_prop)
    exact ((integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).const_mul Cfac).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun v => hF_strip x v hx0 hx2)
  have hF_horiz : ∀ (l : Filter ℝ), Tendsto (fun T : ℝ => |T|) l atTop →
      Tendsto (fun T : ℝ => ∫ x in (0 : ℝ)..(2 : ℝ), F ((x : ℂ) + (T : ℂ) * I)) l (𝓝 0) := by
    intro l hl
    have hlim : Tendsto (fun T : ℝ => (Cfac * |(2 : ℝ) - 0|) * rexp (-(1 / 2 : ℝ) * T ^ 2)) l (𝓝 0) := by
      simpa using (tendsto_exp_neg_half_sq l hl).const_mul (Cfac * |(2 : ℝ) - 0|)
    refine squeeze_zero_norm' (Eventually.of_forall fun T => ?_) hlim
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := (2 : ℝ))
      (f := fun x : ℝ => F ((x : ℂ) + (T : ℂ) * I))
      (C := Cfac * rexp (-(1 / 2 : ℝ) * T ^ 2))
      (fun x hx => by rw [Set.uIoc_of_le (by norm_num)] at hx; exact hF_strip x T hx.1.le hx.2)
    refine hbd.trans_eq ?_; ring
  have hshift_F : ∫ v : ℝ, F ((2 : ℂ) + (v : ℂ) * I) =
      ∫ v : ℝ, F ((0 : ℂ) + (v : ℂ) * I) := by
    have h := shift_line_holomorphic F 0 2 (by norm_num) hF_diff
      (by simpa using hF_line_int 2 (by norm_num) le_rfl)
      (by simpa using hF_line_int 0 le_rfl (by norm_num))
      (hF_horiz atTop tendsto_abs_atTop_atTop)
      (hF_horiz atBot tendsto_abs_atBot_atTop)
    simpa using h
  have hint_eq : ∫ v : ℝ, riemannZeta ((2 : ℂ) + (v : ℂ) * I + I * (τ : ℂ)) *
        (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) *
        cexp (((2 : ℂ) + (v : ℂ) * I) ^ 2) =
      (∫ v : ℝ, P v) + ∫ v : ℝ, F ((0 : ℂ) + (v : ℂ) * I) := by
    simp_rw [hsplit_fn]
    rw [integral_add hP_int (by simpa using hF_line_int 2 (by norm_num) le_rfl), hshift_F]
  rw [hint_eq, mul_add]
  have hF_zero_bd : ‖(1 / (2 * (π : ℂ))) * ∫ v : ℝ, F ((0 : ℂ) + (v : ℂ) * I)‖ ≤
      3 * C0 * J * ((|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)) := by
    have hpref : ‖(1 / (2 * (π : ℂ)))‖ ≤ 1 := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, div_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    rw [norm_mul]
    have hpt_bd : ∀ v : ℝ,
        ‖F ((0 : ℂ) + (v : ℂ) * I)‖ ≤
          (3 * C0 * ((|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2))) *
          ((|v| + 2) ^ 2 * rexp (-v ^ 2)) := by
      intro v
      dsimp [F]
      rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hM, H3Proof.norm_cexp_sq]
      have hr : ((0 : ℂ) + (v : ℂ) * I).re = 0 := by simp
      have hi : ((0 : ℂ) + (v : ℂ) * I).im = v := by simp
      rw [hr, hi, Real.rpow_zero, mul_one, show (0 : ℝ) ^ 2 - v ^ 2 = -v ^ 2 by ring]
      have hs_eq : (0 : ℂ) + (v : ℂ) * I + I * (τ : ℂ) =
          I * ((τ + v : ℝ) : ℂ) := by push_cast; ring
      rw [hs_eq]
      have hzr := hC0 (τ + v)
      have hfac : |τ + v| + 2 ≤ (|τ| + 2) * (|v| + 2) := by
        have := abs_add_le τ v; nlinarith [abs_nonneg τ, abs_nonneg v]
      have hrpow_fac : (|τ + v| + 2) ^ (1 / 2 : ℝ) ≤ (|τ| + 2) ^ (1 / 2 : ℝ) * (|v| + 2) := by
        calc (|τ + v| + 2) ^ (1 / 2 : ℝ)
            ≤ ((|τ| + 2) * (|v| + 2)) ^ (1 / 2 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hfac (by norm_num)
          _ = (|τ| + 2) ^ (1 / 2 : ℝ) * (|v| + 2) ^ (1 / 2 : ℝ) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ ≤ (|τ| + 2) ^ (1 / 2 : ℝ) * (|v| + 2) := by
              gcongr
              calc (|v| + 2) ^ (1 / 2 : ℝ) ≤ (|v| + 2) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg v]) (by norm_num)
                _ = |v| + 2 := Real.rpow_one _
      have hlog_fac : Real.log (|τ + v| + 2) ≤ 3 * Real.log (|τ| + 2) * (|v| + 2) := by
        have h1 : Real.log (|τ + v| + 2) ≤ Real.log (|τ| + 2) + Real.log (|v| + 2) := by
          calc Real.log (|τ + v| + 2) ≤ Real.log ((|τ| + 2) * (|v| + 2)) :=
                Real.log_le_log (by positivity) hfac
            _ = Real.log (|τ| + 2) + Real.log (|v| + 2) := Real.log_mul (by positivity) (by positivity)
        have hlt_v : Real.log (|v| + 2) ≤ |v| + 2 := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < |v| + 2 by positivity)]
        have hlogτ : (1 / 2 : ℝ) ≤ Real.log (|τ| + 2) := by
          have : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          exact this.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg τ]))
        nlinarith [abs_nonneg v]
      have hlog_nn : 0 ≤ Real.log (|τ + v| + 2) := Real.log_nonneg (by linarith [abs_nonneg (τ + v)])
      have hprod_le : (|τ + v| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ + v| + 2) ≤
          3 * ((|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)) * (|v| + 2) ^ 2 := by
        have hmul := mul_le_mul hrpow_fac hlog_fac hlog_nn (by positivity)
        linarith
      have hzr2 : ‖riemannZeta₀ (I * ((τ + v : ℝ) : ℂ))‖ ≤
          3 * C0 * ((|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)) * (|v| + 2) ^ 2 := by
        calc ‖riemannZeta₀ (I * ((τ + v : ℝ) : ℂ))‖
            ≤ C0 * ((|τ + v| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ + v| + 2)) := by linarith
          _ ≤ C0 * (3 * ((|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)) * (|v| + 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hprod_le hC0_pos.le
          _ = _ := by ring
      calc ‖riemannZeta₀ (I * ((τ + v : ℝ) : ℂ))‖ * rexp (-v ^ 2)
          ≤ (3 * C0 * ((|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)) * (|v| + 2) ^ 2) *
              rexp (-v ^ 2) := mul_le_mul_of_nonneg_right hzr2 (Real.exp_pos _).le
        _ = _ := by ring
    have hint_bd : ‖∫ v : ℝ, F ((0 : ℂ) + (v : ℂ) * I)‖ ≤
        3 * C0 * J * ((|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom_int := hv_int.const_mul (3 * C0 * ((|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)))
      have hmono := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        hdom_int (Eventually.of_forall hpt_bd)
      rw [integral_const_mul] at hmono
      linarith
    have hnn : 0 ≤ ‖∫ v : ℝ, F ((0 : ℂ) + (v : ℂ) * I)‖ := norm_nonneg _
    nlinarith
  have hP_bd := norm_pole_integral_le hM τ
  have h1_le : (1 : ℝ) ≤ 2 * ((|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)) := by
    have h2 : (1 : ℝ) ≤ (|τ| + 2) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg τ]) (by norm_num)
    have h3 : (1 / 2 : ℝ) ≤ Real.log (|τ| + 2) := by
      have : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      exact this.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg τ]))
    nlinarith
  have hC1 : rexp 1 ≤ C := le_trans (by linarith) (le_max_left _ _)
  have hC2 : 2 + 3 * C0 * J ≤ C := le_trans (by linarith) (le_max_right _ _)
  have htri := norm_add_le ((1 / (2 * (π : ℂ))) * ∫ v : ℝ, P v)
    ((1 / (2 * (π : ℂ))) * ∫ v : ℝ, F ((0 : ℂ) + (v : ℂ) * I))
  have hposA : 0 ≤ (M : ℝ) * rexp (-τ ^ 2) := by positivity
  have hposB : 0 ≤ (|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith [abs_nonneg τ]))
  nlinarith

/- ### 5. Halasz Duality + T0 Subdivision -> Huxley Large Values Bound -/

lemma sum_exp_neg_sq_separated (W : Finset ℝ)
    (hsep : ∀ t1 ∈ W, ∀ t2 ∈ W, t1 ≠ t2 → 1 ≤ |t1 - t2|) (t1 : ℝ) :
    ∑ t2 ∈ W, rexp (-(t1 - t2) ^ 2) ≤ 4 := by
  by_cases hne : W.Nonempty
  · set K : ℕ := (W.image (fun t2 => ⌊|t1 - t2|⌋₊)).max' (hne.image _) + 1
    have hpart : ∑ t2 ∈ W, rexp (-(t1 - t2) ^ 2) =
        ∑ k ∈ Finset.range K,
          ∑ t2 ∈ W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k), rexp (-(t1 - t2) ^ 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := W) (t := Finset.range K)
        (g := fun t2 => ⌊|t1 - t2|⌋₊)]
      intro t2 ht2; rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.le_max' (W.image (fun t2 => ⌊|t1 - t2|⌋₊))
        ⌊|t1 - t2|⌋₊ (Finset.mem_image_of_mem _ ht2))
    rw [hpart]
    have hfiber_card : ∀ k : ℕ, (W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k)).card ≤ 2 := by
      intro k
      set F := W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k)
      set Fp := F.filter (fun t2 => t1 ≤ t2)
      set Fm := F.filter (fun t2 => t2 < t1)
      have hunion : F = Fp ∪ Fm := by
        ext x; simp only [Fp, Fm, Finset.mem_union, Finset.mem_filter]; constructor
        · intro hx; by_cases h : t1 ≤ x; exact Or.inl ⟨hx, h⟩; exact Or.inr ⟨hx, lt_of_not_ge h⟩
        · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
      have hp1 : Fp.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
        by_contra hab; simp only [Fp, F, Finset.mem_filter] at ha hb
        have hsep_ab := hsep a ha.1.1 b hb.1.1 hab
        have hka1 : (k : ℝ) ≤ |t1 - a| := by rw [← ha.1.2]; exact Nat.floor_le (abs_nonneg _)
        have hka2 : |t1 - a| < (k : ℝ) + 1 := by rw [← ha.1.2]; exact Nat.lt_floor_add_one _
        have hkb1 : (k : ℝ) ≤ |t1 - b| := by rw [← hb.1.2]; exact Nat.floor_le (abs_nonneg _)
        have hkb2 : |t1 - b| < (k : ℝ) + 1 := by rw [← hb.1.2]; exact Nat.lt_floor_add_one _
        rw [abs_of_nonpos (by linarith)] at hka1 hka2 hkb1 hkb2
        have : |a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith
      have hm1 : Fm.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
        by_contra hab; simp only [Fm, F, Finset.mem_filter] at ha hb
        have hsep_ab := hsep a ha.1.1 b hb.1.1 hab
        have hka1 : (k : ℝ) ≤ |t1 - a| := by rw [← ha.1.2]; exact Nat.floor_le (abs_nonneg _)
        have hka2 : |t1 - a| < (k : ℝ) + 1 := by rw [← ha.1.2]; exact Nat.lt_floor_add_one _
        have hkb1 : (k : ℝ) ≤ |t1 - b| := by rw [← hb.1.2]; exact Nat.floor_le (abs_nonneg _)
        have hkb2 : |t1 - b| < (k : ℝ) + 1 := by rw [← hb.1.2]; exact Nat.lt_floor_add_one _
        rw [abs_of_pos (by linarith)] at hka1 hka2 hkb1 hkb2
        have : |a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith
      calc F.card = (Fp ∪ Fm).card := by rw [hunion]
        _ ≤ Fp.card + Fm.card := Finset.card_union_le _ _
        _ ≤ 2 := by omega
    have hfiber_sum : ∀ k ∈ Finset.range K,
        ∑ t2 ∈ W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k), rexp (-(t1 - t2) ^ 2) ≤
          2 * (rexp (-1)) ^ k := by
      intro k _
      have hterm : ∀ t2 ∈ W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k),
          rexp (-(t1 - t2) ^ 2) ≤ (rexp (-1)) ^ k := by
        intro t2 ht2
        have hk : ⌊|t1 - t2|⌋₊ = k := (Finset.mem_filter.mp ht2).2
        have hkle : (k : ℝ) ≤ |t1 - t2| := by rw [← hk]; exact Nat.floor_le (abs_nonneg _)
        rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
        have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : k ≤ k * k := Nat.le_mul_self k
          exact_mod_cast (by simpa [sq] using this : k ≤ k ^ 2)
        have hsq : (k : ℝ) ^ 2 ≤ (t1 - t2) ^ 2 := by
          rw [← sq_abs (t1 - t2)]; exact pow_le_pow_left₀ (Nat.cast_nonneg k) hkle 2
        linarith
      calc ∑ t2 ∈ W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k), rexp (-(t1 - t2) ^ 2)
          ≤ ∑ _t2 ∈ W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k), (rexp (-1)) ^ k :=
            Finset.sum_le_sum hterm
        _ = ((W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k)).card : ℝ) * (rexp (-1)) ^ k := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (rexp (-1)) ^ k := by gcongr; exact_mod_cast hfiber_card k
    calc ∑ k ∈ Finset.range K,
            ∑ t2 ∈ W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k), rexp (-(t1 - t2) ^ 2)
        ≤ ∑ k ∈ Finset.range K, 2 * (rexp (-1)) ^ k := Finset.sum_le_sum hfiber_sum
      _ = 2 * ∑ k ∈ Finset.range K, (rexp (-1)) ^ k := by rw [Finset.mul_sum]
      _ ≤ 2 * (1 / (1 - rexp (-1))) := by
          gcongr
          have hr_lt : rexp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
          have hr_nn : 0 ≤ rexp (-1) := (Real.exp_pos _).le
          rw [geom_sum_eq hr_lt.ne]
          have h1 : ((rexp (-1)) ^ K - 1) / (rexp (-1) - 1) =
              (1 - (rexp (-1)) ^ K) / (1 - rexp (-1)) := by
            field_simp [sub_ne_zero.mpr hr_lt.ne, sub_ne_zero.mpr hr_lt.ne']; ring
          rw [h1]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn K]) (by linarith)
      _ ≤ 4 := by
          have he : rexp (-1) ≤ 1 / 2 := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
            linarith [Real.add_one_le_exp (1 : ℝ)]
          have h1 : 1 / (1 - rexp (-1)) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
          linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty]; norm_num

lemma halasz_duality_interval {C_H : ℝ} (hCH_pos : 0 < C_H)
    (hCH : ∀ (M : ℕ) (τ : ℝ), 1 ≤ M →
      ‖HKernel M τ‖ ≤
        C_H * ((M : ℝ) * rexp (-τ ^ 2) + (|τ| + 2) ^ (1 / 2 : ℝ) * Real.log (|τ| + 2)))
    {M : ℕ} (hM : 1 ≤ M) (a : ℕ → ℂ) {T1 T0 V : ℝ} (hT0 : 0 ≤ T0) (hV : 0 < V)
    (W0 : Finset ℝ) (hW0_rng : ∀ t ∈ W0, T1 ≤ t ∧ t ≤ T1 + T0)
    (hW0_sep : ∀ t1 ∈ W0, ∀ t2 ∈ W0, t1 ≠ t2 → 1 ≤ |t1 - t2|)
    (hW0_val : ∀ t ∈ W0, V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(I * (t : ℂ)))‖) :
    let G := ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2
    ((W0.card : ℝ) * V) ^ 2 ≤
      24 * C_H * G * (M : ℝ) * (W0.card : ℝ) +
        6 * C_H * G * (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2) * (W0.card : ℝ) ^ 2 := by
  intro G
  set D : ℝ → ℂ := fun t => ∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(I * (t : ℂ)))
  set c : ℝ → ℂ := fun t => if D t = 0 then 1 else starRingEnd ℂ (D t) / ((‖D t‖ : ℝ) : ℂ)
  have hc_norm : ∀ t : ℝ, ‖c t‖ = 1 := by
    intro t; dsimp [c]; split_ifs with h0
    · simp
    · rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr h0)]
  have hc_mul : ∀ t : ℝ, (c t * D t).re = ‖D t‖ := by
    intro t; dsimp [c]; split_ifs with h0
    · simp [h0]
    · have h1 : starRingEnd ℂ (D t) * D t = ((‖D t‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [div_mul_eq_mul_div, h1, ← Complex.ofReal_div, Complex.ofReal_re, sq,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr h0)]
  have hstep1 : (W0.card : ℝ) * V ≤
      ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ := by
    calc (W0.card : ℝ) * V
        = ∑ _t ∈ W0, V := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ W0, ‖D t‖ := Finset.sum_le_sum fun t ht => hW0_val t ht
      _ = (∑ t ∈ W0, c t * D t).re := by rw [Complex.re_sum]; exact Finset.sum_congr rfl fun t _ => (hc_mul t).symm
      _ = (∑ n ∈ Finset.Ioc M (2 * M), a n * ∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))).re := by
          congr 1; dsimp [D]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun t _ => by ring
      _ ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * ∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ n ∈ Finset.Ioc M (2 * M), ‖a n * ∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ :=
          norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun n _ => norm_mul _ _
  have hCS : ((W0.card : ℝ) * V) ^ 2 ≤
      G * ∑ n ∈ Finset.Ioc M (2 * M), ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 := by
    have hsq := sq_le_sq' (by linarith [mul_nonneg (Nat.cast_nonneg W0.card) hV.le]) hstep1
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hterm_eq : ∀ n : ℕ,
      wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 =
      (∑ t1 ∈ W0, ∑ t2 ∈ W0,
        (c t1 * starRingEnd ℂ (c t2)) *
          (((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(I * ((t1 - t2 : ℝ) : ℂ))))).re := by
    intro n
    have hns : ((‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 : ℝ) : ℂ) =
        (∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))) *
          starRingEnd ℂ (∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre := congrArg Complex.re hns
    rw [Complex.ofReal_re] at hre
    have hre2 : wGauss M n *
        ((∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))) *
          starRingEnd ℂ (∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ))))).re =
        (((wGauss M n : ℝ) : ℂ) *
          ((∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))) *
            starRingEnd ℂ (∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))))).re := by
      simp [Complex.mul_re]
    rw [hre, hre2]; congr 1
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [wGauss]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      have hconj_pow : starRingEnd ℂ ((n : ℂ) ^ (-(I * (t2 : ℂ)))) =
          (n : ℂ) ^ (I * (t2 : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne]
        have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
        rw [hlog, ← Complex.exp_conj]; congr 1
        rw [map_mul, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]; ring
      have hprod_pow : (n : ℂ) ^ (-(I * (t1 : ℂ))) * (n : ℂ) ^ (I * (t2 : ℂ)) =
          (n : ℂ) ^ (-(I * ((t1 - t2 : ℝ) : ℂ))) := by
        rw [← Complex.cpow_add _ _ hn_ne]; congr 1; push_cast; ring
      rw [map_mul, hconj_pow]
      calc ((wGauss M n : ℝ) : ℂ) *
            ((c t1 * (n : ℂ) ^ (-(I * (t1 : ℂ)))) *
              (starRingEnd ℂ (c t2) * (n : ℂ) ^ (I * (t2 : ℂ))))
          = (c t1 * starRingEnd ℂ (c t2)) * (((wGauss M n : ℝ) : ℂ) *
              ((n : ℂ) ^ (-(I * (t1 : ℂ))) * (n : ℂ) ^ (I * (t2 : ℂ)))) := by ring
        _ = _ := by rw [hprod_pow]
  have hsumm_pair : ∀ t1 t2 : ℝ,
      Summable (fun n : ℕ =>
        (c t1 * starRingEnd ℂ (c t2)) *
          (((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(I * ((t1 - t2 : ℝ) : ℂ))))) :=
    fun t1 t2 => (summable_wGauss_mul M hM (t1 - t2)).mul_left _
  have hsumm_w : Summable (fun n : ℕ =>
      wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2) := by
    simp_rw [hterm_eq]
    exact Complex.reCLM.summable (summable_sum fun t1 _ => summable_sum fun t2 _ => hsumm_pair t1 t2)
  have hsmooth : ∑ n ∈ Finset.Ioc M (2 * M),
      ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 ≤
      6 * ∑' n : ℕ, wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 := by
    calc ∑ n ∈ Finset.Ioc M (2 * M), ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2
        ≤ ∑ n ∈ Finset.Ioc M (2 * M),
            6 * (wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hw := wGauss_ge_inv_six hM hn
          nlinarith [sq_nonneg ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖]
      _ = 6 * ∑ n ∈ Finset.Ioc M (2 * M),
            wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 6 * ∑' n : ℕ, wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 := by
          gcongr
          exact Summable.sum_le_tsum (Finset.Ioc M (2 * M))
            (fun n _ => mul_nonneg (wGauss_nonneg M n) (sq_nonneg _)) hsumm_w
  have htsum_eq : ∑' n : ℕ, wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 =
      (∑ t1 ∈ W0, ∑ t2 ∈ W0, (c t1 * starRingEnd ℂ (c t2)) * HKernel M (t1 - t2)).re := by
    simp_rw [hterm_eq]
    have hsumC : Summable (fun n : ℕ => ∑ t1 ∈ W0, ∑ t2 ∈ W0,
        (c t1 * starRingEnd ℂ (c t2)) *
          (((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(I * ((t1 - t2 : ℝ) : ℂ))))) :=
      summable_sum fun t1 _ => summable_sum fun t2 _ => hsumm_pair t1 t2
    have hre_tsum : (∑' n : ℕ, (∑ t1 ∈ W0, ∑ t2 ∈ W0,
        (c t1 * starRingEnd ℂ (c t2)) *
          (((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(I * ((t1 - t2 : ℝ) : ℂ))))).re) =
        (∑' n : ℕ, ∑ t1 ∈ W0, ∑ t2 ∈ W0,
          (c t1 * starRingEnd ℂ (c t2)) *
            (((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(I * ((t1 - t2 : ℝ) : ℂ))))).re :=
      (Complex.reCLM.map_tsum hsumC).symm
    rw [hre_tsum]; congr 1
    rw [Summable.tsum_finsetSum (fun t1 _ => summable_sum fun t2 _ => hsumm_pair t1 t2)]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Summable.tsum_finsetSum (fun t2 _ => hsumm_pair t1 t2)]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    rw [tsum_mul_left]; rfl
  have hdouble_bd : ∑' n : ℕ, wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2 ≤
      4 * C_H * (M : ℝ) * (W0.card : ℝ) +
        C_H * (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2) * (W0.card : ℝ) ^ 2 := by
    rw [htsum_eq]
    refine (Complex.re_le_norm _).trans ?_
    calc ‖∑ t1 ∈ W0, ∑ t2 ∈ W0, (c t1 * starRingEnd ℂ (c t2)) * HKernel M (t1 - t2)‖
        ≤ ∑ t1 ∈ W0, ∑ t2 ∈ W0, ‖(c t1 * starRingEnd ℂ (c t2)) * HKernel M (t1 - t2)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun t1 _ => norm_sum_le _ _)
      _ = ∑ t1 ∈ W0, ∑ t2 ∈ W0, ‖HKernel M (t1 - t2)‖ := by
          refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
          rw [norm_mul, norm_mul, hc_norm, Complex.norm_conj, hc_norm, mul_one, one_mul]
      _ ≤ ∑ t1 ∈ W0, ∑ t2 ∈ W0,
            C_H * ((M : ℝ) * rexp (-(t1 - t2) ^ 2) +
              (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2)) := by
          refine Finset.sum_le_sum fun t1 ht1 => Finset.sum_le_sum fun t2 ht2 => ?_
          refine (hCH M (t1 - t2) hM).trans ?_
          have hdiff : |t1 - t2| ≤ T0 := abs_le.mpr
            ⟨by linarith [(hW0_rng t1 ht1).1, (hW0_rng t2 ht2).2],
             by linarith [(hW0_rng t1 ht1).2, (hW0_rng t2 ht2).1]⟩
          have h1 : (|t1 - t2| + 2) ^ (1 / 2 : ℝ) ≤ (T0 + 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          have h2 : Real.log (|t1 - t2| + 2) ≤ Real.log (T0 + 2) :=
            Real.log_le_log (by positivity) (by linarith)
          have hlog_nn : 0 ≤ Real.log (|t1 - t2| + 2) :=
            Real.log_nonneg (by linarith [abs_nonneg (t1 - t2)])
          have hmul : (|t1 - t2| + 2) ^ (1 / 2 : ℝ) * Real.log (|t1 - t2| + 2) ≤
              (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2) :=
            mul_le_mul h1 h2 hlog_nn (by positivity)
          nlinarith
      _ = C_H * (M : ℝ) * (∑ t1 ∈ W0, ∑ t2 ∈ W0, rexp (-(t1 - t2) ^ 2)) +
            C_H * (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2) * (W0.card : ℝ) ^ 2 := by
          have hexp : ∀ t1 t2 : ℝ,
              C_H * ((M : ℝ) * rexp (-(t1 - t2) ^ 2) +
                (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2)) =
              C_H * (M : ℝ) * rexp (-(t1 - t2) ^ 2) +
                C_H * (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2) := fun _ _ => by ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ 4 * C_H * (M : ℝ) * (W0.card : ℝ) +
            C_H * (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2) * (W0.card : ℝ) ^ 2 := by
          have hsum4 : ∑ t1 ∈ W0, ∑ t2 ∈ W0, rexp (-(t1 - t2) ^ 2) ≤ 4 * (W0.card : ℝ) := by
            calc ∑ t1 ∈ W0, ∑ t2 ∈ W0, rexp (-(t1 - t2) ^ 2)
                ≤ ∑ _t1 ∈ W0, (4 : ℝ) := Finset.sum_le_sum fun t1 _ => sum_exp_neg_sq_separated W0 hW0_sep t1
              _ = 4 * (W0.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          have hmul4 : C_H * (M : ℝ) * (∑ t1 ∈ W0, ∑ t2 ∈ W0, rexp (-(t1 - t2) ^ 2)) ≤
              4 * C_H * (M : ℝ) * (W0.card : ℝ) := by
            calc C_H * (M : ℝ) * (∑ t1 ∈ W0, ∑ t2 ∈ W0, rexp (-(t1 - t2) ^ 2))
                ≤ C_H * (M : ℝ) * (4 * (W0.card : ℝ)) := mul_le_mul_of_nonneg_left hsum4 (by positivity)
              _ = 4 * C_H * (M : ℝ) * (W0.card : ℝ) := by ring
          linarith
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ((W0.card : ℝ) * V) ^ 2
      ≤ G * (6 * ∑' n : ℕ, wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(I * (t : ℂ)))‖ ^ 2) :=
        hCS.trans (mul_le_mul_of_nonneg_left hsmooth hG_nn)
    _ ≤ G * (6 * (4 * C_H * (M : ℝ) * (W0.card : ℝ) +
          C_H * (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2) * (W0.card : ℝ) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdouble_bd (by norm_num)) hG_nn
    _ = _ := by ring

lemma separated_card_le {T1 T0 : ℝ} (hT0 : 0 ≤ T0) (W : Finset ℝ)
    (hrng : ∀ t ∈ W, T1 ≤ t ∧ t ≤ T1 + T0)
    (hsep : ∀ t1 ∈ W, ∀ t2 ∈ W, t1 ≠ t2 → 1 ≤ |t1 - t2|) :
    (W.card : ℝ) ≤ T0 + 1 := by
  set K : ℕ := ⌊T0⌋₊ + 1
  have hinj : ∀ a ∈ W, ∀ b ∈ W, ⌊a - T1⌋₊ = ⌊b - T1⌋₊ → a = b := by
    intro a ha b hb heq
    by_contra hab
    have h1 := hsep a ha b hb hab
    have ha0 : 0 ≤ a - T1 := by linarith [(hrng a ha).1]
    have hb0 : 0 ≤ b - T1 := by linarith [(hrng b hb).1]
    have ha_lo := Nat.floor_le ha0; have ha_hi := Nat.lt_floor_add_one (a - T1)
    have hb_lo := Nat.floor_le hb0; have hb_hi := Nat.lt_floor_add_one (b - T1)
    rw [heq] at ha_lo ha_hi
    have : |a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hmaps : ∀ a ∈ W, ⌊a - T1⌋₊ ∈ Finset.range K := by
    intro a ha; rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(hrng a ha).2]))
  have hcard : W.card ≤ K := by
    calc W.card = (W.image (fun a => ⌊a - T1⌋₊)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range K).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = K := Finset.card_range K
  have hKR : (K : ℝ) ≤ T0 + 1 := by dsimp [K]; push_cast; linarith [Nat.floor_le hT0]
  exact (by exact_mod_cast hcard : (W.card : ℝ) ≤ (K : ℝ)).trans hKR

theorem huxley_large_values :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (a : ℕ → ℂ) (T V : ℝ) (W : Finset ℝ),
      1 ≤ M → 2 ≤ T → 0 < V →
      (∀ t ∈ W, T ≤ t ∧ t ≤ 2 * T) →
      (∀ t1 ∈ W, ∀ t2 ∈ W, t1 ≠ t2 → 1 ≤ |t1 - t2|) →
      (∀ t ∈ W, V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(I * (t : ℂ)))‖) →
      let G := ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2
      (W.card : ℝ) ≤
        C * (G * (M : ℝ) / V ^ 2 +
          T * (Real.log (T + 2)) ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6)) := by
  obtain ⟨C_H, hCH_pos, hCH⟩ := HKernel_reflection_bound
  set A : ℝ := 6 * C_H
  have hA_pos : 0 < A := by dsimp [A]; positivity
  set C : ℝ := max (8 * A) (24 * A * (2 * A) ^ 2 + 6 * (2 * A) ^ 2)
  refine ⟨C, by positivity, fun M a T V W hM hT hV hW_rng hW_sep hW_val => ?_⟩
  intro G
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL_pos : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  by_cases hW_emp : W = ∅
  · rw [hW_emp, Finset.card_empty, Nat.cast_zero]; positivity
  have hW_ne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW_emp
  have hV2_le_GM : V ^ 2 ≤ G * (M : ℝ) := by
    obtain ⟨t0, ht0⟩ := hW_ne
    have h1 := hW_val t0 ht0
    have htri : ‖∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(I * (t0 : ℂ)))‖ ≤
        ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ := by
      refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun n hn => ?_)
      have hn_pos : 0 < n := by simp only [Finset.mem_Ioc] at hn; omega
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn_pos]
      have hre : (-(I * (t0 : ℂ))).re = 0 := by simp
      rw [hre, Real.rpow_zero, mul_one]
    have hsq := sq_le_sq' (by linarith) (h1.trans htri)
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Ioc M (2 * M)) (f := fun n => ‖a n‖)
    rw [Nat.card_Ioc, show 2 * M - M = M by omega] at hcs
    linarith
  have hG_pos : 0 < G := by
    by_contra hle; push Not at hle
    have hG0 : G = 0 := le_antisymm hle hG_nn
    rw [hG0, zero_mul] at hV2_le_GM
    nlinarith [sq_pos_of_pos hV]
  set L : ℝ := Real.log (T + 2)
  have hsub_bd : ∀ (T1 T0 : ℝ) (W0 : Finset ℝ), 0 ≤ T0 → T0 ≤ T →
      (∀ t ∈ W0, T1 ≤ t ∧ t ≤ T1 + T0) →
      (∀ t1 ∈ W0, ∀ t2 ∈ W0, t1 ≠ t2 → 1 ≤ |t1 - t2|) →
      (∀ t ∈ W0, V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(I * (t : ℂ)))‖) →
      A * G * (T0 + 2) ^ (1 / 2 : ℝ) * L ≤ V ^ 2 / 2 →
      (W0.card : ℝ) ≤ 8 * A * G * (M : ℝ) / V ^ 2 := by
    intro T1 T0 W0 hT0 hT0_le hrng hsep hval hcond
    have hd := halasz_duality_interval hCH_pos hCH hM a hT0 hV W0 hrng hsep hval
    have hlog_le : Real.log (T0 + 2) ≤ L := Real.log_le_log (by linarith) (by linarith)
    have hquad_le : 6 * C_H * G * (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2) ≤ V ^ 2 / 2 := by
      calc 6 * C_H * G * (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2)
          ≤ A * G * (T0 + 2) ^ (1 / 2 : ℝ) * L := by dsimp [A]; gcongr
        _ ≤ V ^ 2 / 2 := hcond
    have hW2 : (V ^ 2 / 2) * (W0.card : ℝ) ^ 2 ≤ 4 * A * G * (M : ℝ) * (W0.card : ℝ) := by
      have h1 : (6 * C_H * G * (T0 + 2) ^ (1 / 2 : ℝ) * Real.log (T0 + 2)) * (W0.card : ℝ) ^ 2 ≤
          (V ^ 2 / 2) * (W0.card : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hquad_le (sq_nonneg _)
      have h2 : 24 * C_H * G * (M : ℝ) * (W0.card : ℝ) = 4 * A * G * (M : ℝ) * (W0.card : ℝ) := by
        dsimp [A]; ring
      nlinarith
    by_cases h0 : W0.card = 0
    · rw [h0, Nat.cast_zero]; positivity
    · have hpos : (0 : ℝ) < (W0.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      rw [le_div_iff₀ (sq_pos_of_pos hV)]
      nlinarith
  set B0 : ℝ := (V ^ 2 / (2 * A * G * L)) ^ 2
  have hB0_pos : 0 < B0 := by dsimp [B0]; positivity
  have hB0_rpow : B0 ^ (1 / 2 : ℝ) = V ^ 2 / (2 * A * G * L) := by
    dsimp [B0]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hinvB0 : 1 / B0 = (2 * A) ^ 2 * L ^ 2 * (G ^ 2 / V ^ 4) := by
    dsimp [B0]; rw [div_pow, one_div_div]; ring
  -- Case 1: T + 2 ≤ B0 (single interval [T, 2T])
  by_cases hcase1 : T + 2 ≤ B0
  · have hcond : A * G * (T + 2) ^ (1 / 2 : ℝ) * L ≤ V ^ 2 / 2 := by
      have hr : (T + 2) ^ (1 / 2 : ℝ) ≤ B0 ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hcase1 (by norm_num)
      rw [hB0_rpow] at hr
      calc A * G * (T + 2) ^ (1 / 2 : ℝ) * L
          ≤ A * G * (V ^ 2 / (2 * A * G * L)) * L := by gcongr
        _ = V ^ 2 / 2 := by field_simp [hA_pos.ne', hG_pos.ne', hL_pos.ne']
    have hbd := hsub_bd T T W (by linarith) le_rfl (fun t ht => by
      have := hW_rng t ht; exact ⟨this.1, by linarith [this.2]⟩) hW_sep hW_val hcond
    have hC1 : 8 * A ≤ C := le_max_left _ _
    have hnn1 : 0 ≤ G * (M : ℝ) / V ^ 2 := by positivity
    have hnn2 : 0 ≤ T * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6) := by positivity
    have hrew : 8 * A * G * (M : ℝ) / V ^ 2 = 8 * A * (G * (M : ℝ) / V ^ 2) := by ring
    nlinarith
  push Not at hcase1
  -- Case 2: 3 ≤ B0 < T + 2 (subdivide [T, 2T] into intervals of length T0 = B0 - 2)
  by_cases hcase2 : 3 ≤ B0
  · set T0 : ℝ := B0 - 2
    have hT0_ge1 : 1 ≤ T0 := by dsimp [T0]; linarith
    have hT0_le : T0 ≤ T := by dsimp [T0]; linarith
    set K : ℕ := ⌊T / T0⌋₊ + 1
    have hcov : W ⊆ (Finset.range K).biUnion (fun j =>
        W.filter (fun t => T + (j : ℝ) * T0 ≤ t ∧ t ≤ T + ((j + 1 : ℕ) : ℝ) * T0)) := by
      intro t ht; rw [Finset.mem_biUnion]
      set j : ℕ := ⌊(t - T) / T0⌋₊
      have ht_lo : 0 ≤ (t - T) / T0 := div_nonneg (by linarith [(hW_rng t ht).1]) (by linarith)
      have hj_lt : j < K := by
        dsimp [j, K]
        exact Nat.lt_succ_of_le (Nat.floor_mono
          (div_le_div_of_nonneg_right (by linarith [(hW_rng t ht).2]) (by linarith)))
      refine ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨ht, ?_, ?_⟩⟩
      · have := (le_div_iff₀ (by linarith : 0 < T0)).mp (Nat.floor_le ht_lo); linarith
      · have := (div_lt_iff₀ (by linarith : 0 < T0)).mp (Nat.lt_floor_add_one ((t - T) / T0))
        push_cast; linarith
    have hcond : A * G * (T0 + 2) ^ (1 / 2 : ℝ) * L ≤ V ^ 2 / 2 := by
      have hT02 : T0 + 2 = B0 := by dsimp [T0]; ring
      rw [hT02, hB0_rpow]
      exact le_of_eq (by field_simp [hA_pos.ne', hG_pos.ne', hL_pos.ne'])
    have hcard_le : (W.card : ℝ) ≤ (K : ℝ) * (8 * A * G * (M : ℝ) / V ^ 2) := by
      have hc1 : W.card ≤ ∑ j ∈ Finset.range K,
          (W.filter (fun t => T + (j : ℝ) * T0 ≤ t ∧ t ≤ T + ((j + 1 : ℕ) : ℝ) * T0)).card :=
        (Finset.card_le_card hcov).trans Finset.card_biUnion_le
      calc (W.card : ℝ)
          ≤ ∑ j ∈ Finset.range K,
              ((W.filter (fun t => T + (j : ℝ) * T0 ≤ t ∧ t ≤ T + ((j + 1 : ℕ) : ℝ) * T0)).card : ℝ) := by
            exact_mod_cast hc1
        _ ≤ ∑ _j ∈ Finset.range K, (8 * A * G * (M : ℝ) / V ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine hsub_bd (T + (j : ℝ) * T0) T0 _ (by linarith) hT0_le ?_ ?_ ?_ hcond
            · intro t ht; have h := (Finset.mem_filter.mp ht).2
              exact ⟨h.1, by push_cast at h; linarith [h.2]⟩
            · intro t1 ht1 t2 ht2 hne
              exact hW_sep t1 (Finset.mem_filter.mp ht1).1 t2 (Finset.mem_filter.mp ht2).1 hne
            · intro t ht; exact hW_val t (Finset.mem_filter.mp ht).1
        _ = (K : ℝ) * (8 * A * G * (M : ℝ) / V ^ 2) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hK_le : (K : ℝ) ≤ 1 + 3 * T / B0 := by
      dsimp [K]; push_cast
      have hfl : (⌊T / T0⌋₊ : ℝ) ≤ T / T0 := Nat.floor_le (by positivity)
      have hT0_ge : B0 / 3 ≤ T0 := by dsimp [T0]; linarith
      have hdiv : T / T0 ≤ 3 * T / B0 := by
        calc T / T0 ≤ T / (B0 / 3) := div_le_div_of_nonneg_left (by linarith) (by positivity) hT0_ge
          _ = 3 * T / B0 := by ring
      linarith
    have hprod_le : (1 + 3 * T / B0) * (8 * A * G * (M : ℝ) / V ^ 2) =
        8 * A * (G * (M : ℝ) / V ^ 2) +
          24 * A * (2 * A) ^ 2 * (T * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6)) := by
      have h1 : 3 * T / B0 = 3 * T * (1 / B0) := by ring
      rw [h1, hinvB0]; ring
    have hC1 : 8 * A ≤ C := le_max_left _ _
    have hC2 : 24 * A * (2 * A) ^ 2 ≤ C :=
      (le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _)
    have hstep := hcard_le.trans (mul_le_mul_of_nonneg_right hK_le (by positivity))
    rw [hprod_le] at hstep
    have hnn1 : 0 ≤ G * (M : ℝ) / V ^ 2 := by positivity
    have hnn2 : 0 ≤ T * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6) := by positivity
    nlinarith
  push Not at hcase2
  -- Case 3: B0 < 3
  have hcard_triv : (W.card : ℝ) ≤ 2 * T := by
    have h := separated_card_le (T1 := T) (T0 := T) (by linarith) W
      (fun t ht => by have := hW_rng t ht; exact ⟨this.1, by linarith [this.2]⟩) hW_sep
    linarith
  have h1_le_ratio : (1 : ℝ) ≤ G * (M : ℝ) / V ^ 2 := (one_le_div (sq_pos_of_pos hV)).mpr hV2_le_GM
  have h13_lt : (1 / 3 : ℝ) ≤ 1 / B0 := by rw [one_div_le_one_div (by norm_num) hB0_pos]; linarith
  have hmul : (1 / 3 : ℝ) ≤ (2 * A) ^ 2 * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6) := by
    calc (1 / 3 : ℝ) = (1 : ℝ) * (1 / 3) := by ring
      _ ≤ (G * (M : ℝ) / V ^ 2) * (1 / B0) := mul_le_mul h1_le_ratio h13_lt (by norm_num) (by positivity)
      _ = (2 * A) ^ 2 * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6) := by rw [hinvB0]; ring
  have h2T : 2 * T ≤ 6 * (2 * A) ^ 2 * (T * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6)) := by
    have := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 6 * T by linarith); linarith
  have hC2 : 6 * (2 * A) ^ 2 ≤ C :=
    le_trans (by linarith [show (0 : ℝ) ≤ 24 * A * (2 * A) ^ 2 by positivity]) (le_max_right _ _)
  have hnn1 : 0 ≤ G * (M : ℝ) / V ^ 2 := by positivity
  have hnn2 : 0 ≤ T * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6) := by positivity
  have hCb : 6 * (2 * A) ^ 2 * (T * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6)) ≤
      C * (T * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6)) := mul_le_mul_of_nonneg_right hC2 hnn2
  have hCa : 0 ≤ C * (G * (M : ℝ) / V ^ 2) := by positivity
  change (W.card : ℝ) ≤ C * (G * (M : ℝ) / V ^ 2 + T * L ^ 2 * (G ^ 3 * (M : ℝ) / V ^ 6))
  linarith

end HuxleyLargeValues

namespace HuxleyBlocks
open Complex
/-- Divisor bound `d(n) ≪_ε n^ε`. -/
def H3 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    (ArithmeticFunction.sigma 0 n : ℝ) ≤ C * (n : ℝ) ^ ε

private lemma nat_eq_prod_primeFactors (n : ℕ) (hn : n ≠ 0) :
    n = ∏ p ∈ n.primeFactors, p ^ (n.factorization p) := by
  have h := (Nat.prod_factorization_pow_eq_self hn).symm
  rwa [Finsupp.prod, Nat.support_factorization] at h

private lemma sigma_zero_eq_prod_primeFactors (n : ℕ) (hn : n ≠ 0) :
    ArithmeticFunction.sigma 0 n = ∏ p ∈ n.primeFactors, (n.factorization p + 1) := by
  rw [ArithmeticFunction.isMultiplicative_sigma.multiplicative_factorization (ArithmeticFunction.sigma 0) hn,
    Finsupp.prod, Nat.support_factorization]
  refine Finset.prod_congr rfl fun p hp => ?_
  exact ArithmeticFunction.sigma_zero_apply_prime_pow (Nat.prime_of_mem_primeFactors hp)

private lemma bernoulli_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (e : ℕ) :
    1 + (e : ℝ) * δ ≤ (1 + δ) ^ e := by
  induction e with
  | zero => simp
  | succ k ih =>
    push_cast
    calc 1 + ((k : ℝ) + 1) * δ
        ≤ (1 + (k : ℝ) * δ) * (1 + δ) := by
          have : 0 ≤ (k : ℝ) * δ * δ := by positivity
          linarith
      _ ≤ (1 + δ) ^ k * (1 + δ) := by gcongr
      _ = (1 + δ) ^ (k + 1) := by rw [pow_succ]

theorem divisorBound : H3 := by
  intro ε hε
  have h2ε : (1 : ℝ) < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  set δ : ℝ := (2 : ℝ) ^ ε - 1
  have hδ : 0 < δ := sub_pos.mpr h2ε
  set K : ℝ := 1 + 1 / δ
  have hK1 : 1 ≤ K := by
    have : 0 < 1 / δ := by positivity
    linarith
  have hKpos : 0 < K := by linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((2 : ℝ) ^ (1 / ε))
  refine ⟨K ^ M, pow_pos hKpos M, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  rw [sigma_zero_eq_prod_primeFactors n hn0, Nat.cast_prod]
  have hfac : (n : ℝ) = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) := by
    have := congr_arg (fun m : ℕ => (m : ℝ)) (nat_eq_prod_primeFactors n hn0)
    simpa [Nat.cast_prod, Nat.cast_pow] using this
  have hpow : (n : ℝ) ^ ε = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    rw [hfac, Real.finsetProd_rpow]
    intro p _
    positivity
  rw [hpow]
  have hterm : ∀ p ∈ n.primeFactors,
      ((n.factorization p + 1 : ℕ) : ℝ) ≤
        (if p < M then K else 1) * ((p : ℝ) ^ (n.factorization p)) ^ ε := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
    have hp0 : (0 : ℝ) ≤ (p : ℝ) := by positivity
    set e := n.factorization p
    have hrpow : ((p : ℝ) ^ e) ^ ε = ((p : ℝ) ^ ε) ^ e := by
      rw [← Real.rpow_natCast (p : ℝ) e, ← Real.rpow_mul hp0, mul_comm, Real.rpow_mul hp0,
        Real.rpow_natCast]
    rw [hrpow]
    split_ifs with hlt
    · have h1 : (1 + δ) ^ e ≤ ((p : ℝ) ^ ε) ^ e := by
        gcongr
        calc (1 + δ : ℝ) = (2 : ℝ) ^ ε := by ring
          _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by norm_num) hp2 (le_of_lt hε)
      have hbern : (1 : ℝ) + (e : ℝ) * δ ≤ (1 + δ) ^ e := bernoulli_nonneg (le_of_lt hδ) e
      have hke : ((e + 1 : ℕ) : ℝ) ≤ K * (1 + (e : ℝ) * δ) := by
        push_cast
        have hmul : K * (1 + (e : ℝ) * δ) = (e : ℝ) + 1 + (e : ℝ) * δ + 1 / δ := by
          dsimp [K]; field_simp; ring
        rw [hmul]
        have : 0 ≤ (e : ℝ) * δ := by positivity
        have : 0 ≤ 1 / δ := by positivity
        linarith
      calc ((e + 1 : ℕ) : ℝ) ≤ K * (1 + (e : ℝ) * δ) := hke
        _ ≤ K * (1 + δ) ^ e := by gcongr
        _ ≤ K * ((p : ℝ) ^ ε) ^ e := by gcongr
    · rw [one_mul]
      have hMle : (2 : ℝ) ^ (1 / ε) ≤ (p : ℝ) := by
        have hMp : (M : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_not_gt hlt
        linarith
      have h2le : (2 : ℝ) ≤ (p : ℝ) ^ ε := by
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / ε)) ^ ε := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel (ne_of_gt hε), Real.rpow_one]
          _ ≤ (p : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) hMle (le_of_lt hε)
      have hnat : ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := e))
      calc ((e + 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ e := hnat
        _ ≤ ((p : ℝ) ^ ε) ^ e := by gcongr
  calc ∏ p ∈ n.primeFactors, ((n.factorization p + 1 : ℕ) : ℝ)
      ≤ ∏ p ∈ n.primeFactors, ((if p < M then K else 1) * ((p : ℝ) ^ (n.factorization p)) ^ ε) := by
        refine Finset.prod_le_prod (fun p _ => by positivity) hterm
    _ = (∏ p ∈ n.primeFactors, if p < M then K else 1) *
        ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ ε := Finset.prod_mul_distrib
    _ ≤ K ^ M * ∏ p ∈ n.primeFactors, ((p : ℝ) ^ (n.factorization p)) ^ ε := by
        gcongr
        rw [← Finset.prod_filter]
        have hcard : (n.primeFactors.filter (· < M)).card ≤ M := by
          calc (n.primeFactors.filter (· < M)).card
              ≤ (Finset.range M).card := by
                refine Finset.card_le_card fun p hp => ?_
                simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
                exact hp.2
            _ = M := Finset.card_range M
        rw [Finset.prod_const]
        exact pow_le_pow_right₀ hK1 hcard

lemma pow_expand (N : ℕ) (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ))
    (k : ℕ) : ∃ b : ℕ → ℂ, (∀ m, ‖b m‖ ≤ (ArithmeticFunction.sigma 0 m : ℝ) ^ (2 * k)) ∧
      (∀ m, b m ≠ 0 → (N + 1) ^ k ≤ m) ∧
      ∀ ρ : ℂ, (∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-ρ)) ^ k =
        ∑ m ∈ Finset.Icc 1 ((2 * N) ^ k), b m * (m : ℂ) ^ (-ρ) := by
  induction k with
  | zero =>
    refine ⟨fun m => if m = 1 then 1 else 0, fun m => ?_, fun m hm => ?_, fun ρ => ?_⟩
    · dsimp only; split_ifs <;> simp
    · simp only [ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hm
      simp [hm]
    · simp
  | succ k ih =>
    obtain ⟨b, hb, hbs, hbe⟩ := ih
    refine ⟨fun m => ∑ n ∈ Finset.Ioc N (2 * N), ∑ j ∈ Finset.Icc 1 ((2 * N) ^ k),
        if n * j = m then a n * b j else 0, fun m => ?_, fun m hm => ?_, fun ρ => ?_⟩
    · -- coefficient bound
      dsimp only
      by_cases hm0 : m = 0
      · subst hm0
        rw [Finset.sum_eq_zero]
        · simp
        intro n hn
        rw [Finset.sum_eq_zero]
        intro j hj
        have : 1 ≤ n := by simp at hn; omega
        have : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        rw [if_neg]
        exact (Nat.mul_pos (by omega) (by omega)).ne'
      set d : ℝ := (ArithmeticFunction.sigma 0 m : ℝ) with hd
      have hd0 : 0 ≤ d := by positivity
      have hinner : ∀ n ∈ Finset.Ioc N (2 * N),
          ‖∑ j ∈ Finset.Icc 1 ((2 * N) ^ k), if n * j = m then a n * b j else 0‖ ≤
            if n ∣ m then d ^ (2 * k + 1) else 0 := by
        intro n hn
        have hn1 : 0 < n := by simp at hn; omega
        by_cases hnm : n ∣ m
        · obtain ⟨q, rfl⟩ := hnm
          rw [if_pos (dvd_mul_right n q)]
          have : ∀ j, (n * j = n * q) ↔ (j = q) := fun j =>
            ⟨fun h => Nat.eq_of_mul_eq_mul_left hn1 h, fun h => by rw [h]⟩
          simp_rw [this]
          rw [Finset.sum_ite_eq']
          split_ifs with hq
          · rw [norm_mul]
            have hq0 : q ≠ 0 := by rintro rfl; simp at hm0
            have h1 : (ArithmeticFunction.sigma 0 n : ℝ) ≤ d := by
              rw [hd]; simp only [ArithmeticFunction.sigma_zero_apply]
              exact_mod_cast Finset.card_le_card
                (Nat.divisors_subset_of_dvd hm0 (dvd_mul_right n q))
            have h2 : (ArithmeticFunction.sigma 0 q : ℝ) ≤ d := by
              rw [hd]; simp only [ArithmeticFunction.sigma_zero_apply]
              exact_mod_cast Finset.card_le_card
                (Nat.divisors_subset_of_dvd hm0 (dvd_mul_left q n))
            calc ‖a n‖ * ‖b q‖ ≤ d * d ^ (2 * k) :=
                  mul_le_mul ((ha n).trans h1) ((hb q).trans
                    (pow_le_pow_left₀ (by positivity) h2 _)) (norm_nonneg _) hd0
              _ = d ^ (2 * k + 1) := by ring
          · simp; positivity
        · rw [if_neg hnm, Finset.sum_eq_zero]
          · simp
          intro j _
          rw [if_neg]
          rintro rfl
          exact hnm (dvd_mul_right n j)
      calc ‖∑ n ∈ Finset.Ioc N (2 * N), ∑ j ∈ Finset.Icc 1 ((2 * N) ^ k),
            if n * j = m then a n * b j else 0‖
          ≤ ∑ n ∈ Finset.Ioc N (2 * N),
            ‖∑ j ∈ Finset.Icc 1 ((2 * N) ^ k), if n * j = m then a n * b j else 0‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ Finset.Ioc N (2 * N), if n ∣ m then d ^ (2 * k + 1) else 0 :=
            Finset.sum_le_sum hinner
        _ = ((Finset.Ioc N (2 * N)).filter (· ∣ m)).card * d ^ (2 * k + 1) := by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
              nsmul_eq_mul]
        _ ≤ d * d ^ (2 * k + 1) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [hd]; simp only [ArithmeticFunction.sigma_zero_apply]
            exact_mod_cast Finset.card_le_card (fun n hn => by
              simp only [Finset.mem_filter] at hn
              exact Nat.mem_divisors.mpr ⟨hn.2, hm0⟩)
        _ = d ^ (2 * (k + 1)) := by ring
    · -- support
      obtain ⟨n, hn, hn'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
      obtain ⟨j, hj, hj'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn'
      split_ifs at hj' with hnj
      · have hbj : b j ≠ 0 := right_ne_zero_of_mul hj'
        have h1 := hbs j hbj
        have h2 : N + 1 ≤ n := by simp at hn; omega
        rw [← hnj, pow_succ, mul_comm ((N + 1) ^ k)]
        exact Nat.mul_le_mul h2 h1
      · exact absurd rfl hj'
    · -- identity
      rw [pow_succ, hbe ρ, Finset.sum_mul_sum, Finset.sum_comm]
      symm
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro n hn
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j hj
      have hmem : n * j ∈ Finset.Icc 1 ((2 * N) ^ (k + 1)) := by
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at hj hn ⊢
        refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
        rw [pow_succ, mul_comm n]
        exact Nat.mul_le_mul hj.2 hn.2
      simp_rw [ite_mul, zero_mul]
      rw [Finset.sum_ite_eq, if_pos hmem]
      push_cast
      rw [Complex.natCast_mul_natCast_cpow]
      ring


lemma sum_eq_of_supp {S S' : Finset ℕ} {f : ℕ → ℂ} (h : ∀ m, f m ≠ 0 → m ∈ S ∧ m ∈ S') :
    ∑ m ∈ S, f m = ∑ m ∈ S', f m := by
  have e1 : ∑ m ∈ S ∩ S', f m = ∑ m ∈ S, f m :=
    Finset.sum_subset Finset.inter_subset_left (fun m hm hn => by
      by_contra hf; exact hn (Finset.mem_inter.mpr ⟨hm, (h m hf).2⟩))
  have e2 : ∑ m ∈ S ∩ S', f m = ∑ m ∈ S', f m :=
    Finset.sum_subset Finset.inter_subset_right (fun m hm hn => by
      by_contra hf; exact hn (Finset.mem_inter.mpr ⟨(h m hf).1, hm⟩))
  rw [← e1, e2]

/-- The `k`-th power split into `k + 1` dyadic blocks `(2^i N^k, 2^{i+1} N^k]`. -/
lemma block_split (N : ℕ) (hN : 1 ≤ N) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ)) (k : ℕ) (hk : 0 < k) :
    ∃ b : ℕ → ℕ → ℂ, (∀ i m, ‖b i m‖ ≤ (ArithmeticFunction.sigma 0 m : ℝ) ^ (2 * k)) ∧
      (∀ i m, b i m ≠ 0 → 2 ^ i * N ^ k ≤ m ∧ m ≤ 2 * (2 ^ i * N ^ k)) ∧
      ∀ s : ℂ, (∑ n ∈ Finset.Ioc N (2 * N), c n * (n : ℂ) ^ (-s)) ^ k =
        ∑ i ∈ Finset.range (k + 1),
          ∑ m ∈ Finset.Ioc (2 ^ i * N ^ k) (2 * (2 ^ i * N ^ k)), b i m * (m : ℂ) ^ (-s) := by
  obtain ⟨b, hb, hbs, hbe⟩ := pow_expand N c hc k
  have hNk : 0 < N ^ k := pow_pos hN k
  have hL : (2 * N) ^ k = 2 ^ k * N ^ k := mul_pow 2 N k
  let idx (m : ℕ) := Nat.log 2 ((m - 1) / N ^ k)
  have loc (m : ℕ) (hm : b m ≠ 0) : m ∈ Finset.Ioc (2 ^ idx m * N ^ k) (2 * (2 ^ idx m * N ^ k)) := by
    have hlt : N ^ k < m := lt_of_lt_of_le (Nat.pow_lt_pow_left (Nat.lt_succ_self N) hk.ne') (hbs m hm)
    have hq : (m - 1) / N ^ k ≠ 0 := (Nat.div_pos (by omega) hNk).ne'
    have e1 := le_trans (Nat.mul_le_mul_right (N ^ k) (Nat.pow_log_le_self 2 hq))
      (Nat.div_mul_le_self (m - 1) (N ^ k))
    have e2 := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ((m - 1) / N ^ k)
    have e3 := Nat.lt_div_mul_add (a := m - 1) hNk
    have e4 : (m - 1) / N ^ k * N ^ k + N ^ k ≤ 2 ^ (idx m + 1) * N ^ k := by
      rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ e2
    rw [pow_succ', mul_assoc] at e4
    rw [Finset.mem_Ioc]
    constructor
    · unfold idx; omega
    · omega
  refine ⟨fun i m => if m ∈ Finset.Icc 1 ((2 * N) ^ k) ∧ idx m = i then b m else 0,
    fun i m => ?_, fun i m hm => ?_, fun s => ?_⟩
  · dsimp only; split_ifs
    · exact hb m
    · rw [norm_zero]; positivity
  · dsimp only at hm
    split_ifs at hm with h
    · obtain ⟨_, rfl⟩ := h
      exact ⟨(Finset.mem_Ioc.mp (loc m hm)).1.le, (Finset.mem_Ioc.mp (loc m hm)).2⟩
    · exact absurd rfl hm
  · rw [hbe s]
    have hin : ∀ i, ∑ m ∈ Finset.Ioc (2 ^ i * N ^ k) (2 * (2 ^ i * N ^ k)),
        (if m ∈ Finset.Icc 1 ((2 * N) ^ k) ∧ idx m = i then b m else 0) *
          (m : ℂ) ^ (-s) =
        ∑ m ∈ Finset.Icc 1 ((2 * N) ^ k),
        (if m ∈ Finset.Icc 1 ((2 * N) ^ k) ∧ idx m = i then b m else 0) *
          (m : ℂ) ^ (-s) := by
      intro i
      apply sum_eq_of_supp
      intro m hm
      have hm' : (if m ∈ Finset.Icc 1 ((2 * N) ^ k) ∧ idx m = i then b m
          else 0) ≠ 0 := left_ne_zero_of_mul hm
      have hsup := hm'
      split_ifs at hsup with h
      · obtain ⟨hm1, rfl⟩ := h
        exact ⟨loc m hsup, hm1⟩
      · exact absurd rfl hsup
    simp_rw [hin]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro m hm
    simp only [hm, true_and, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos]
    rw [Finset.mem_range, Nat.lt_succ_iff]
    have : (m - 1) / N ^ k ≤ 2 ^ k := by
      have h := Nat.div_le_div_right (c := N ^ k) ((Nat.sub_le m 1).trans (Finset.mem_Icc.mp hm).2)
      rwa [hL, Nat.mul_div_cancel _ hNk] at h
    calc idx m ≤ Nat.log 2 (2 ^ k) := Nat.log_mono_right this
      _ = k := Nat.log_pow (by norm_num) k

/-- Removing the real part: Taylor expansion of `n^{-(β - σ)}` around `n = N`. -/
lemma re_remove (N : ℕ) (hN : 1 ≤ N) (a : ℕ → ℂ) (σ : ℝ) (hσ : 0 ≤ σ) (ρ : ℂ)
    (h1 : σ ≤ ρ.re) (h2 : ρ.re ≤ σ + 1 / 3) (J : ℕ) (hJ : 1 ≤ J) :
    ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-ρ)‖ ≤
      ∑ j ∈ Finset.range J, ‖∑ n ∈ Finset.Ioc N (2 * N),
        (if n ∈ Finset.Ioc N (2 * N) then a n * ((Real.log ((n : ℝ) / N) : ℝ) : ℂ) ^ j else 0) *
          (n : ℂ) ^ (-((σ : ℂ) + ρ.im * I))‖ +
      2 * (1 / 4) ^ J * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ := by
  set x : ℝ := ρ.re - σ with hxdef
  set s : ℂ := (σ : ℂ) + ρ.im * I with hsdef
  have hx0 : 0 ≤ x := by linarith
  have hx1 : x ≤ 1 / 3 := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set D : ℕ → ℂ := fun j => ∑ n ∈ Finset.Ioc N (2 * N),
        (if n ∈ Finset.Ioc N (2 * N) then a n * ((Real.log ((n : ℝ) / N) : ℝ) : ℂ) ^ j else 0) *
          (n : ℂ) ^ (-s) with hDdef
  set P : ℕ → ℝ := fun n => ∑ j ∈ Finset.range J,
    (-x * Real.log ((n : ℝ) / N)) ^ j / (j.factorial : ℝ) with hPdef
  set R : ℕ → ℝ := fun n => Real.exp (-x * Real.log ((n : ℝ) / N)) - P n with hRdef
  have hLb : ∀ n ∈ Finset.Ioc N (2 * N), 0 ≤ Real.log ((n : ℝ) / N) ∧
      Real.log ((n : ℝ) / N) ≤ 0.6931471808 := by
    intro n hn
    obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
    have hn1' : (N : ℝ) ≤ n := by exact_mod_cast hn1.le
    have hn2' : (n : ℝ) ≤ 2 * N := by exact_mod_cast hn2
    constructor
    · exact Real.log_nonneg ((one_le_div hN0).mpr hn1')
    · calc Real.log ((n : ℝ) / N) ≤ Real.log 2 :=
            Real.log_le_log (div_pos (by linarith) hN0) ((div_le_iff₀ hN0).mpr hn2')
        _ ≤ 0.6931471808 := Real.log_two_lt_d9.le
  have hR : ∀ n ∈ Finset.Ioc N (2 * N), |R n| ≤ 2 * (1 / 4) ^ J := by
    intro n hn
    obtain ⟨hl0, hl1⟩ := hLb n hn
    have hy : |-x * Real.log ((n : ℝ) / N)| ≤ 1 / 4 := by
      rw [abs_le]; constructor <;> nlinarith
    have hb := Real.exp_bound (hy.trans (by norm_num)) (n := J) (by omega)
    calc |R n| ≤ |-x * Real.log ((n : ℝ) / N)| ^ J * (J.succ / (J.factorial * J)) := hb
      _ ≤ (1 / 4) ^ J * 2 := by
          gcongr
          rw [div_le_iff₀ (by positivity)]
          have hf : (1 : ℝ) ≤ J.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos J)
          have hJ' : (1 : ℝ) ≤ J := by exact_mod_cast hJ
          push_cast; nlinarith
      _ = 2 * (1 / 4) ^ J := by ring
  have hpow : ∀ n ∈ Finset.Ioc N (2 * N), (n : ℂ) ^ (-ρ) =
      (n : ℂ) ^ (-s) * ((((N : ℝ) ^ (-x) * Real.exp (-x * Real.log ((n : ℝ) / N)) : ℝ)) : ℂ) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by
      have := (Finset.mem_Ioc.mp hn).1; exact_mod_cast (show 0 < n by omega)
    have hreal : (N : ℝ) ^ (-x) * Real.exp (-x * Real.log ((n : ℝ) / N)) = (n : ℝ) ^ (-x) := by
      rw [Real.rpow_def_of_pos hN0, Real.rpow_def_of_pos hn0, ← Real.exp_add,
        Real.log_div hn0.ne' hN0.ne']
      ring_nf
    have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn0.ne'
    rw [hreal, Complex.ofReal_cpow hn0.le, Complex.ofReal_natCast, ← Complex.cpow_add _ _ hnc]
    congr 1
    apply Complex.ext <;> simp [hsdef, hxdef]
    ring
  have hD : ∑ j ∈ Finset.range J, (((-x) ^ j / (j.factorial : ℝ) : ℝ) : ℂ) * D j =
      ∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-s) * ((P n : ℝ) : ℂ) := by
    simp only [hDdef, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro n hn
    simp only [if_pos hn, hPdef]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow]; ring
  have hsum : ∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-ρ) =
      (((N : ℝ) ^ (-x) : ℝ) : ℂ) * (∑ j ∈ Finset.range J, (((-x) ^ j / (j.factorial : ℝ) : ℝ) : ℂ) * D j +
        ∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-s) * ((R n : ℝ) : ℂ)) := by
    rw [hD, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro n hn
    rw [hpow n hn]
    simp only [hRdef]
    push_cast
    ring
  have hNx : ‖(((N : ℝ) ^ (-x) : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)
  have hX : ‖∑ j ∈ Finset.range J, (((-x) ^ j / (j.factorial : ℝ) : ℝ) : ℂ) * D j‖ ≤
      ∑ j ∈ Finset.range J, ‖D j‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    have : ‖(((-x) ^ j / (j.factorial : ℝ) : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_nonneg hx0,
        Nat.abs_cast, div_le_one (by positivity)]
      calc x ^ j ≤ 1 := pow_le_one₀ hx0 (by linarith)
        _ ≤ j.factorial := Nat.one_le_cast.mpr (Nat.factorial_pos j)
    calc _ ≤ 1 * ‖D j‖ := mul_le_mul_of_nonneg_right this (norm_nonneg _)
      _ = _ := one_mul _
  have hY : ‖∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-s) * ((R n : ℝ) : ℂ)‖ ≤
      2 * (1 / 4) ^ J * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
    have hn0 : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast_cpow_of_pos hn0]
    have h1 : (n : ℝ) ^ (-s).re ≤ 1 := by
      apply Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn0)
      simp [hsdef]; linarith
    have := hR n hn
    calc ‖a n‖ * (n : ℝ) ^ (-s).re * |R n| ≤ ‖a n‖ * 1 * (2 * (1 / 4) ^ J) := by gcongr
      _ = _ := by ring
  rw [hsum, norm_mul]
  calc _ ≤ 1 * (∑ j ∈ Finset.range J, ‖D j‖ + 2 * (1 / 4) ^ J * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖) := by
        gcongr
        exact (norm_add_le _ _).trans (add_le_add hX hY)
    _ = _ := one_mul _

lemma Mpow_pos (T x M e : ℝ) (K : ℕ) (hT : 1 ≤ T) (hlo : T ^ x ≤ M) (hhi : M ≤ 2 ^ K * T ^ x)
    (he0 : 0 ≤ e) (he4 : e ≤ 4) : M ^ e ≤ 16 ^ K * T ^ (x * e) := by
  have hT0 : 0 < T := by linarith
  have hTx : 0 < T ^ x := Real.rpow_pos_of_pos hT0 x
  calc M ^ e ≤ (2 ^ K * T ^ x) ^ e := Real.rpow_le_rpow (hTx.le.trans hlo) hhi he0
    _ = ((2 : ℝ) ^ K) ^ e * T ^ (x * e) := by
        rw [Real.mul_rpow (by positivity) hTx.le, ← Real.rpow_mul hT0.le]
    _ ≤ ((2 : ℝ) ^ K) ^ (4 : ℝ) * T ^ (x * e) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) he4) (by positivity)
    _ = 16 ^ K * T ^ (x * e) := by
        rw [show ((2 : ℝ) ^ K) ^ (4 : ℝ) = 16 ^ K by
          rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul,
            mul_comm, pow_mul]
          norm_num]

lemma Mpow_neg (T x M e : ℝ) (hT : 0 < T) (hlo : T ^ x ≤ M) (he : e ≤ 0) :
    M ^ e ≤ T ^ (x * e) := by
  rw [Real.rpow_mul hT.le]
  exact Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hT x) hlo he

end HuxleyBlocks

namespace HuxleyBlocks
open Complex

lemma blockHuxley : ∃ C : ℝ, 0 < C ∧ ∀ (T σ B thr : ℝ) (M : ℕ) (b : ℕ → ℂ) (Q : Finset ℝ),
    2 ≤ T → 1 ≤ M → 0 ≤ σ → 0 < thr → (∀ m, ‖b m‖ ≤ B) →
    (∀ γ ∈ Q, T ≤ γ ∧ γ ≤ 2 * T) → (∀ γ ∈ Q, ∀ γ' ∈ Q, γ ≠ γ' → 1 ≤ |γ - γ'|) →
    (∀ γ ∈ Q, thr ≤ ‖∑ m ∈ Finset.Ioc M (2 * M), b m * (m : ℂ) ^ (-((σ : ℂ) + γ * I))‖) →
    (Q.card : ℝ) ≤ C * ((M : ℝ) ^ (2 - 2 * σ) * (B / thr) ^ 2 +
      T * (M : ℝ) ^ (4 - 6 * σ) * Real.log (T + 2) ^ 2 * (B / thr) ^ 6) := by
  obtain ⟨C,hC,h⟩ := HuxleyLargeValues.huxley_large_values
  refine ⟨C,hC,?_⟩
  intro T σ B thr M b Q hT hM hσ ht hb hQ hsep hbig
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  have hT0 : 0 < T := by linarith
  let a := fun n => b n * (n : ℂ) ^ (-(σ : ℂ))
  have val (γ : ℝ) (hγ : γ ∈ Q) : thr ≤ ‖∑ m ∈ Finset.Ioc M (2 * M),
      a m * (m : ℂ) ^ (-(I * γ))‖ := by
    refine (hbig γ hγ).trans_eq (congrArg norm (Finset.sum_congr rfl ?_))
    intro m hm
    have hm0 : (m : ℂ) ≠ 0 := by
      have := (Finset.mem_Ioc.mp hm).1; exact_mod_cast (show m ≠ 0 by omega)
    dsimp [a]
    rw [mul_assoc, ← Complex.cpow_add _ _ hm0]
    congr 2; ring
  have hG : ∑ m ∈ Finset.Ioc M (2 * M), ‖a m‖ ^ 2 ≤ M * (B * (M : ℝ) ^ (-σ)) ^ 2 := by
    calc _ ≤ ∑ _m ∈ Finset.Ioc M (2 * M), (B * (M : ℝ) ^ (-σ)) ^ 2 := by
              apply Finset.sum_le_sum
              intro m hm
              have hMm := (Finset.mem_Ioc.mp hm).1
              apply pow_le_pow_left₀ (norm_nonneg _)
              dsimp [a]
              rw [norm_mul, Complex.norm_natCast_cpow_of_pos (show 0 < m by omega), neg_re, ofReal_re]
              exact mul_le_mul (hb m) (Real.rpow_le_rpow_of_nonpos hM0
                (by exact_mod_cast hMm.le) (by linarith)) (by positivity) hB
      _ = _ := by rw [Finset.sum_const, Nat.card_Ioc, show 2 * M - M = M by omega, nsmul_eq_mul]
  apply (h M a T thr Q hM hT ht hQ hsep val).trans
  apply mul_le_mul_of_nonneg_left _ hC.le
  calc _ ≤ M * (B * (M : ℝ) ^ (-σ)) ^ 2 * M / thr ^ 2 + T * Real.log (T + 2) ^ 2 *
          ((M * (B * (M : ℝ) ^ (-σ)) ^ 2) ^ 3 * M / thr ^ 6) := by gcongr
    _ = _ := by
      rw [show 2 - 2 * σ = 2 + (-σ) * ↑(2:ℕ) by push_cast; ring,
          show 4 - 6 * σ = 4 + (-σ) * ↑(6:ℕ) by push_cast; ring,
          Real.rpow_add hM0, Real.rpow_add hM0, Real.rpow_mul_natCast hM0.le,
          Real.rpow_mul_natCast hM0.le, Real.rpow_two,
          show (M:ℝ) ^ (4:ℝ) = (M:ℝ)^4 by norm_cast]
      ring

lemma powerChoice (σ u : ℝ) (hs : 23/30 ≤ σ) (hs' : σ ≤ 1) (hu : 0 < u) (hu' : u ≤ 1) :
    ∃ k : ℕ, 0 < k ∧ k ≤ ⌈1 / u⌉₊ ∧ (k : ℝ) * u ≤ 2 ∧
      ((k : ℝ) * u * (2 - 2 * σ) ≤ 3 * (1 - σ) / (3 * σ - 1) ∨
        (k : ℝ) * u * (2 - 2 * σ) ≤ u * (4 * (1 - σ))) ∧
      1 + (k : ℝ) * u * (4 - 6 * σ) ≤ 3 * (1 - σ) / (3 * σ - 1) := by
  let v := 1 / (3 * σ - 1)
  have hd : 0 < 3 * σ - 1 := by linarith
  have hv : 0 < v := by unfold v; positivity
  have hv1 : v ≤ 1 := by unfold v; rw [div_le_iff₀ hd]; linarith
  let k := ⌈v / u⌉₊
  have hlo : v ≤ (k : ℝ) * u := (div_le_iff₀ hu).mp (Nat.le_ceil _)
  have hhi : ((k : ℝ) - 1) * u < v := by
    apply (lt_div_iff₀ hu).mp
    have h : (k : ℝ) < v / u + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  refine ⟨k, Nat.ceil_pos.mpr (by positivity), Nat.ceil_mono (by gcongr), by linarith, ?_, ?_⟩
  · rcases le_or_gt k 2 with hk | hk
    · right
      have h : (k : ℝ) * u ≤ 2 * u := mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hu.le
      nlinarith [mul_le_mul_of_nonneg_right h (show 0 ≤ 2 - 2 * σ by linarith)]
    · left
      have hk3 : (3:ℝ) ≤ k := by exact_mod_cast hk
      have hh : (k:ℝ) * u ≤ 3 / 2 * v := by nlinarith
      calc _ ≤ 3 / 2 * v * (2 - 2 * σ) := mul_le_mul_of_nonneg_right hh (by linarith)
        _ = _ := by unfold v; ring
  · calc _ ≤ 1 + v * (4 - 6 * σ) := by
            exact add_le_add_right (mul_le_mul_of_nonpos_right hlo (by linarith)) _
         _ = _ := by unfold v; field_simp; ring

end HuxleyBlocks

open Complex HuxleyBlocks
set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R2_H2_R2_H3_R1.H2 := by
  refine ⟨detection, ?_⟩
  intro ε hε ν hν
  set K : ℕ := ⌈1 / ν⌉₊ + 2 with hKdef
  have hK2 : 2 ≤ K := by omega
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hKpos : (0 : ℝ) < K := by linarith
  set η : ℝ := min ε 1 / (100 * K) with hηdef
  have hmin0 : 0 < min ε 1 := lt_min hε one_pos
  have hη : 0 < η := by positivity
  have hηε : 100 * K * η ≤ ε := by
    rw [hηdef, mul_div_cancel₀ _ (by positivity)]; exact min_le_left _ _
  have hη1 : η ≤ 1 / 100 := by
    rw [hηdef, div_le_iff₀ (by positivity)]; nlinarith [min_le_right ε 1]
  obtain ⟨C3', hC3', h3'⟩ := divisorBound (η / (K : ℝ) ^ 2) (by positivity)
  set C3 : ℝ := max C3' 1 with hC3def
  have hC3 : 1 ≤ C3 := le_max_right _ _
  have h3 : ∀ n : ℕ, 1 ≤ n →
      (ArithmeticFunction.sigma 0 n : ℝ) ≤ C3 * (n : ℝ) ^ (η / (K : ℝ) ^ 2) := fun n hn =>
    (h3' n hn).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  obtain ⟨C1, hC1, hb1⟩ := blockHuxley
  set CJ : ℝ := 3 / η + 8 with hCJdef
  have hCJ : 1 ≤ CJ := by have : 0 < 3 / η := by positivity
                          linarith
  set Λc : ℝ := C3 ^ (2 * K) * ((K + 1) * (2 * CJ) ^ K) with hΛcdef
  have hΛc : 1 ≤ Λc := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC3)
    (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ (by linarith)))
  set E : ℝ := C1 * (16 ^ K + (2 / η) ^ 2) * Λc ^ 6 with hEdef
  have hE : 0 < E := by positivity
  refine ⟨η, CJ * (K + 1) * E, hη, by positivity, ?_⟩
  intro σ T N a P hσ1 hσ2 hT hN1 hN2 ha hP hsep hbig
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  set W : ℝ := T ^ η with hWdef
  have hW1 : 1 ≤ W := Real.one_le_rpow hT1 hη.le
  have hW0 : 0 < W := by linarith
  have hTη : T ^ (-η) = 1 / W := by rw [Real.rpow_neg hT0.le, one_div]
  have hN1' : (1 : ℝ) ≤ N := le_trans (Real.one_le_rpow hT1 hν.le) hN1
  have hN : 1 ≤ N := by exact_mod_cast hN1'
  have hN0 : (0 : ℝ) < N := by linarith
  -- `N = T^u`
  set u : ℝ := Real.log N / Real.log T with hudef
  have hu : T ^ u = (N : ℝ) := by
    rw [Real.rpow_def_of_pos hT0, hudef, mul_div_cancel₀ _ hlogT.ne', Real.exp_log hN0]
  have huν : ν ≤ u := by
    rw [hudef, le_div_iff₀ hlogT]
    have := Real.log_le_log (by positivity) hN1
    rwa [Real.log_rpow hT0] at this
  have hu0 : 0 < u := lt_of_lt_of_le hν huν
  have huup : u ≤ 1 := by
    rw [hudef, div_le_iff₀ hlogT, one_mul]
    exact Real.log_le_log hN0 hN2
  obtain ⟨k,hk,hku,hx2,ex1,ex2⟩ := powerChoice σ u hσ1 hσ2 hu0 huup
  have hkK : k ≤ K := by
    have : k ≤ ⌈1 / ν⌉₊ := hku.trans (Nat.ceil_mono (one_div_le_one_div_of_le hν huν))
    omega
  have hkK' : (k : ℝ) ≤ K := by exact_mod_cast hkK
  set x : ℝ := k * u with hxdef
  have hNk : (N : ℝ) ^ k = T ^ x := by
    rw [← hu, ← Real.rpow_mul_natCast hT0.le, hxdef]; ring_nf
  -- the Taylor length `J`
  set J : ℕ := ⌈3 * Real.log T⌉₊ + 7 with hJdef
  have hJ1 : 1 ≤ J := by omega
  have hJpos : (0 : ℝ) < J := by exact_mod_cast (show 0 < J by omega)
  have hJb : (J : ℝ) ≤ CJ * W := by
    have h1 : (J : ℝ) ≤ 3 * Real.log T + 8 := by
      have := Nat.ceil_lt_add_one (show 0 ≤ 3 * Real.log T by positivity)
      rw [hJdef]; push_cast; linarith
    have h2 : Real.log T ≤ W / η := Real.log_le_rpow_div hT0.le hη
    have h3 : 3 * (W / η) = 3 / η * W := by ring
    rw [hCJdef]; linarith only [h1, h2, h3, hW1]
  have htail : 2 * (1 / 4 : ℝ) ^ J * (N * (2 * N)) ≤ T ^ (-η) / 2 := by
    have h4 : 8 * T ^ 3 ≤ (4 : ℝ) ^ J := by
      have e1 : Real.exp 1 ≤ 4 := by have := Real.exp_one_lt_d9; linarith
      have e2 : Real.exp (J : ℝ) ≤ 4 ^ J := by
        rw [show (J : ℝ) = J * 1 by ring, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (Real.exp_pos 1).le e1 J
      have e3 : 3 * Real.log T + 7 ≤ (J : ℝ) := by
        have := Nat.le_ceil (3 * Real.log T)
        rw [hJdef]; push_cast; linarith
      have e4 : Real.exp (3 * Real.log T + 7) = T ^ 3 * Real.exp 7 := by
        rw [Real.exp_add, show (3 : ℝ) * Real.log T = ((3 : ℕ) : ℝ) * Real.log T by norm_num,
          Real.exp_nat_mul, Real.exp_log hT0]
      have e5 : 8 ≤ Real.exp 7 := by have := Real.add_one_le_exp (7 : ℝ); linarith
      calc 8 * T ^ 3 ≤ T ^ 3 * Real.exp 7 := by rw [mul_comm]; gcongr
        _ = Real.exp (3 * Real.log T + 7) := e4.symm
        _ ≤ Real.exp J := Real.exp_le_exp.mpr e3
        _ ≤ 4 ^ J := e2
    have hT1' : 1 / T ≤ T ^ (-η) := by
      rw [one_div, ← Real.rpow_neg_one]; exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
    rw [one_div_pow]
    have h4pos : (0 : ℝ) < 4 ^ J := by positivity
    calc 2 * (1 / 4 ^ J) * (N * (2 * N)) = 4 * (N : ℝ) ^ 2 / 4 ^ J := by ring
      _ ≤ 4 * T ^ 2 / (8 * T ^ 3) := by
          apply div_le_div₀ (by positivity) (by gcongr) (by positivity) h4
      _ = 1 / T / 2 := by field_simp; ring
      _ ≤ T ^ (-η) / 2 := by linarith
  -- the coefficients `a_n (log (n/N))^j`
  set c : ℕ → ℕ → ℂ := fun j n => if n ∈ Finset.Ioc N (2 * N) then
    a n * ((Real.log ((n : ℝ) / N) : ℝ) : ℂ) ^ j else 0 with hcdef
  have hc : ∀ j n, ‖c j n‖ ≤ (ArithmeticFunction.sigma 0 n : ℝ) := by
    intro j n
    simp only [hcdef]
    split_ifs with hn
    · obtain ⟨hn1, hn2⟩ := Finset.mem_Ioc.mp hn
      have hn1' : (N : ℝ) ≤ n := by exact_mod_cast hn1.le
      have hn2' : (n : ℝ) ≤ 2 * N := by exact_mod_cast hn2
      have hl0 : 0 ≤ Real.log ((n : ℝ) / N) := Real.log_nonneg ((one_le_div hN0).mpr hn1')
      have hl1 : Real.log ((n : ℝ) / N) ≤ 1 := by
        calc _ ≤ Real.log 2 :=
              Real.log_le_log (div_pos (by linarith) hN0) ((div_le_iff₀ hN0).mpr hn2')
          _ ≤ 1 := by have := Real.log_two_lt_d9; linarith
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hl0]
      calc ‖a n‖ * Real.log ((n : ℝ) / N) ^ j ≤ ‖a n‖ * 1 := by
            gcongr; exact pow_le_one₀ hl0 hl1
        _ ≤ _ := by rw [mul_one]; exact ha n
    · rw [norm_zero]; positivity
  -- one good `j` per point
  have hpt : ∀ ρ ∈ P, ∃ j ∈ Finset.range J, 1 / (2 * J * W) ≤
      ‖∑ n ∈ Finset.Ioc N (2 * N), c j n * (n : ℂ) ^ (-((σ : ℂ) + ρ.im * I))‖ := by
    intro ρ hρ
    obtain ⟨hr1, hr2, -, -⟩ := hP ρ hρ
    have hrem := re_remove N hN a σ (by linarith) ρ hr1 (by linarith) J hJ1
    have hsa : ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ≤ N * (2 * N) := by
      calc _ ≤ ∑ n ∈ Finset.Ioc N (2 * N), (2 * N : ℝ) := Finset.sum_le_sum (fun n hn => by
            have hn2 := (Finset.mem_Ioc.mp hn).2
            calc ‖a n‖ ≤ _ := ha n
              _ ≤ (n : ℝ) := by
                  rw [ArithmeticFunction.sigma_zero_apply]
                  exact_mod_cast Nat.card_divisors_le_self n
              _ ≤ 2 * N := by exact_mod_cast hn2)
        _ = _ := by
            rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, show 2 * N - N = N by omega]
    have hsum : T ^ (-η) / 2 ≤ ∑ j ∈ Finset.range J,
        ‖∑ n ∈ Finset.Ioc N (2 * N), c j n * (n : ℂ) ^ (-((σ : ℂ) + ρ.im * I))‖ := by
      have := hbig ρ hρ
      have h2 : 2 * (1 / 4 : ℝ) ^ J * ∑ n ∈ Finset.Ioc N (2 * N), ‖a n‖ ≤ T ^ (-η) / 2 :=
        (mul_le_mul_of_nonneg_left hsa (by positivity)).trans htail
      simp only [hcdef]; linarith
    have hne : (Finset.range J).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
    apply Finset.exists_le_of_sum_le hne
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    calc (J : ℝ) * (1 / (2 * J * W)) = T ^ (-η) / 2 := by rw [hTη]; field_simp
      _ ≤ _ := hsum
  -- powers and blocks
  have hbsp := fun j => block_split N hN (c j) (hc j) k hk
  choose b hbB hbS hbE using hbsp
  set τ : ℝ := 1 / (2 * J * W) with hτdef
  have hτ0 : 0 < τ := by positivity
  have h2JW : 1 ≤ 2 * J * W := by
    have : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
    exact one_le_mul_of_one_le_of_one_le (by linarith only [this]) hW1
  have hτ1 : τ ≤ 1 := by rw [hτdef, div_le_one (by positivity)]; exact h2JW
  set thr : ℝ := τ ^ k / (k + 1) with hthrdef
  have hthr0 : 0 < thr := by positivity
  have hpt2 : ∀ ρ ∈ P, ∃ p ∈ Finset.range J ×ˢ Finset.range (k + 1), thr ≤
      ‖∑ m ∈ Finset.Ioc (2 ^ p.2 * N ^ k) (2 * (2 ^ p.2 * N ^ k)),
        b p.1 p.2 m * (m : ℂ) ^ (-((σ : ℂ) + ρ.im * I))‖ := by
    intro ρ hρ
    obtain ⟨j, hj, hjb⟩ := hpt ρ hρ
    have hpow : τ ^ k ≤ ∑ i ∈ Finset.range (k + 1),
        ‖∑ m ∈ Finset.Ioc (2 ^ i * N ^ k) (2 * (2 ^ i * N ^ k)),
          b j i m * (m : ℂ) ^ (-((σ : ℂ) + ρ.im * I))‖ := by
      calc τ ^ k ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), c j n * (n : ℂ) ^ (-((σ : ℂ) + ρ.im * I))‖ ^ k :=
            pow_le_pow_left₀ hτ0.le hjb k
        _ = ‖(∑ n ∈ Finset.Ioc N (2 * N), c j n * (n : ℂ) ^ (-((σ : ℂ) + ρ.im * I))) ^ k‖ :=
            (norm_pow _ _).symm
        _ ≤ _ := by rw [hbE j]; exact norm_sum_le _ _
    have hne : (Finset.range (k + 1)).Nonempty := ⟨0, by simp⟩
    have hsum' : ∑ _i ∈ Finset.range (k + 1), thr ≤ ∑ i ∈ Finset.range (k + 1),
        ‖∑ m ∈ Finset.Ioc (2 ^ i * N ^ k) (2 * (2 ^ i * N ^ k)),
          b j i m * (m : ℂ) ^ (-((σ : ℂ) + ρ.im * I))‖ := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hthrdef]
      have e : ((k + 1 : ℕ) : ℝ) * (τ ^ k / (k + 1)) = τ ^ k := by
        push_cast; field_simp
      rw [e]; exact hpow
    obtain ⟨i, hi, hib⟩ := Finset.exists_le_of_sum_le hne hsum'
    exact ⟨(j, i), Finset.mem_product.mpr ⟨hj, hi⟩, hib⟩
  choose! f hfS hf using hpt2
  -- the coefficient bound `B`
  set B : ℝ := C3 ^ (2 * K) * W ^ 6 with hBdef
  have hB1 : 1 ≤ B := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC3) (one_le_pow₀ hW1)
  have hdB : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ T ^ (3 * K) →
      (ArithmeticFunction.sigma 0 m : ℝ) ^ (2 * k) ≤ B := by
    intro m hm1 hmT
    set w : ℝ := T ^ (3 * η / K) with hwdef
    have hw1 : 1 ≤ w := Real.one_le_rpow hT1 (by positivity)
    have hdm : (ArithmeticFunction.sigma 0 m : ℝ) ≤ C3 * w := by
      refine (h3 m hm1).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
      calc (m : ℝ) ^ (η / (K : ℝ) ^ 2) ≤ (T ^ (3 * K)) ^ (η / (K : ℝ) ^ 2) :=
            Real.rpow_le_rpow (by positivity) hmT (by positivity)
        _ = w := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le, hwdef]
            congr 1; push_cast; field_simp
    calc (ArithmeticFunction.sigma 0 m : ℝ) ^ (2 * k) ≤ (C3 * w) ^ (2 * k) :=
          pow_le_pow_left₀ (by positivity) hdm _
      _ ≤ (C3 * w) ^ (2 * K) :=
          pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le hC3 hw1) (by omega)
      _ = B := by
          rw [mul_pow, hBdef, hwdef, hWdef, ← Real.rpow_mul_natCast hT0.le,
            ← Real.rpow_mul_natCast hT0.le]
          congr 2; push_cast; field_simp; ring
  -- the threshold
  have hthr_inv : 1 / thr ≤ (K + 1) * (2 * CJ) ^ K * W ^ (2 * K) := by
    have e : 1 / thr = (k + 1) * (2 * J * W) ^ k := by rw [hthrdef, hτdef, one_div_pow]; field_simp
    rw [e]
    calc ((k : ℝ) + 1) * (2 * J * W) ^ k ≤ (K + 1) * (2 * J * W) ^ K := by
          gcongr
      _ ≤ (K + 1) * (2 * (CJ * W) * W) ^ K := by gcongr
      _ = _ := by
          rw [show 2 * (CJ * W) * W = (2 * CJ) * W ^ 2 by ring, mul_pow, ← pow_mul]; ring
  set Λ₀ : ℝ := Λc * W ^ (2 * K + 6) with hΛ₀def
  have hΛ : B / thr ≤ Λ₀ := by
    rw [div_eq_mul_one_div]
    calc B * (1 / thr) ≤ B * ((K + 1) * (2 * CJ) ^ K * W ^ (2 * K)) := by gcongr
      _ = Λ₀ := by rw [hBdef, hΛ₀def, hΛcdef]; ring
  have hthr1 : thr ≤ 1 := by
    rw [hthrdef, div_le_one (by positivity)]
    calc τ ^ k ≤ 1 := pow_le_one₀ hτ0.le hτ1
      _ ≤ (k : ℝ) + 1 := by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hΛ1 : 1 ≤ B / thr := by rw [le_div_iff₀ hthr0]; linarith
  have hΛ0 : 0 ≤ B / thr := by linarith
  -- the bound for each fibre
  set A : ℝ := 3 * (1 - σ) / (3 * σ - 1) with hAdef
  set D : ℝ := T ^ A + (N : ℝ) ^ (4 * (1 - σ)) with hDdef
  have hD : 0 < D := by positivity
  have hpow1 : T ^ (x * (2 - 2 * σ)) ≤ D := by
    rcases ex1 with e | e
    · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_le hT1 e) (by positivity)
    · apply le_add_of_nonneg_of_le (by positivity)
      rw [← hu, ← Real.rpow_mul hT0.le]
      exact Real.rpow_le_rpow_of_exponent_le hT1 e
  have hpow2 : T * T ^ (x * (4 - 6 * σ)) ≤ D := by
    have h := Real.rpow_le_rpow_of_exponent_le hT1 ex2
    rw [Real.rpow_add hT0, Real.rpow_one] at h
    exact le_add_of_le_of_nonneg h (by positivity)
  have hL : Real.log (T + 2) ≤ (2 / η) * W := by
    calc _ ≤ Real.log (T ^ 2) := Real.log_le_log (by positivity) (by nlinarith only [hT])
      _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (W / η) := by gcongr; exact Real.log_le_rpow_div hT0.le hη
      _ = _ := by ring
  have hL0 : 0 ≤ Real.log (T + 2) := Real.log_nonneg (by linarith)
  set Bnd : ℝ := E * W ^ (12 * K + 38) * D with hBnddef
  have hσ0 : 0 ≤ σ := by linarith
  have hTx2 : T ^ x ≤ T ^ 2 := by
    rw [← Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith)
  have hTK : (2 : ℝ) ^ K ≤ T ^ K := pow_le_pow_left₀ (by norm_num) hT K
  have hfib : ∀ p ∈ Finset.range J ×ˢ Finset.range (k + 1),
      ((P.filter (fun ρ => f ρ = p)).card : ℝ) ≤ Bnd := by
    intro p hp
    obtain ⟨-, hpi⟩ := Finset.mem_product.mp hp
    set F := P.filter (fun ρ => f ρ = p) with hFdef
    set Q : Finset ℝ := F.image Complex.im with hQdef
    have hFP : ∀ ρ ∈ F, ρ ∈ P := fun ρ hρ => (Finset.mem_filter.mp hρ).1
    have hQcard : Q.card = F.card := by
      apply Finset.card_image_of_injOn
      intro ρ hρ ρ' hρ' heq
      by_contra hne
      have := hsep ρ (hFP ρ hρ) ρ' (hFP ρ' hρ') hne
      have heq' : ρ.im = ρ'.im := heq
      rw [heq', sub_self, abs_zero] at this; linarith
    set M : ℕ := 2 ^ p.2 * N ^ k with hMdef
    have hM1 : 1 ≤ M := Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos hN k)
    have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
    have hi : p.2 ≤ k := by have := Finset.mem_range.mp hpi; omega
    have hMlo : T ^ x ≤ (M : ℝ) := by
      rw [hMdef]; push_cast; rw [hNk]
      have : (1 : ℝ) ≤ 2 ^ p.2 := one_le_pow₀ (by norm_num)
      exact le_mul_of_one_le_left (by positivity) this
    have hMhi : (M : ℝ) ≤ 2 ^ K * T ^ x := by
      rw [hMdef]; push_cast; rw [hNk]
      gcongr
      · norm_num
      · exact hi.trans hkK
    have hMleT : (M : ℝ) ≤ T ^ K * T ^ 2 :=
      hMhi.trans (mul_le_mul hTK hTx2 (by positivity) (by positivity))
    have hbB' : ∀ m, ‖b p.1 p.2 m‖ ≤ B := by
      intro m
      by_cases hbm : b p.1 p.2 m = 0
      · rw [hbm, norm_zero]; linarith
      obtain ⟨hm1, hm2⟩ := hbS p.1 p.2 m hbm
      have hm1' : 1 ≤ m := le_trans hM1 hm1
      have hmT : (m : ℝ) ≤ T ^ (3 * K) := by
        have : (m : ℝ) ≤ 2 * M := by exact_mod_cast hm2
        calc (m : ℝ) ≤ 2 * M := this
          _ ≤ T * (T ^ K * T ^ 2) := by gcongr
          _ = T ^ (K + 3) := by ring
          _ ≤ T ^ (3 * K) := pow_le_pow_right₀ hT1 (by omega)
      exact (hbB p.1 p.2 m).trans (hdB m hm1' hmT)
    have hQ1 : ∀ γ ∈ Q, T ≤ γ ∧ γ ≤ 2 * T := by
      rw [hQdef, Finset.forall_mem_image]
      intro ρ hρ
      have := hP ρ (hFP ρ hρ)
      exact ⟨this.2.2.1, this.2.2.2⟩
    have hQ2 : ∀ γ ∈ Q, ∀ γ' ∈ Q, γ ≠ γ' → 1 ≤ |γ - γ'| := by
      rw [hQdef, Finset.forall_mem_image]
      intro ρ hρ
      rw [Finset.forall_mem_image]
      intro ρ' hρ' hne
      exact hsep ρ (hFP ρ hρ) ρ' (hFP ρ' hρ') (fun h => hne (by rw [h]))
    have hQ3 : ∀ γ ∈ Q, thr ≤ ‖∑ m ∈ Finset.Ioc M (2 * M),
        b p.1 p.2 m * (m : ℂ) ^ (-((σ : ℂ) + γ * I))‖ := by
      rw [hQdef, Finset.forall_mem_image]
      intro ρ hρ
      have hfp : f ρ = p := (Finset.mem_filter.mp hρ).2
      have := hf ρ (hFP ρ hρ)
      rw [hfp] at this
      exact this
    rw [← hQcard]
    have hMp : ∀ e : ℝ, 0 ≤ e → e ≤ 4 → (M : ℝ) ^ e ≤ 16 ^ K * T ^ (x * e) :=
      fun e h0 h4 => Mpow_pos T x M e K hT1 hMlo hMhi h0 h4
    have hMn : ∀ e : ℝ, e ≤ 0 → (M : ℝ) ^ e ≤ T ^ (x * e) :=
      fun e he => Mpow_neg T x M e hT0 hMlo he
    have t1 : (M : ℝ) ^ (2 - 2 * σ) ≤ 16 ^ K * D :=
      (hMp _ (by linarith) (by linarith)).trans (mul_le_mul_of_nonneg_left hpow1 (by positivity))
    have t2 : T * (M : ℝ) ^ (4 - 6 * σ) ≤ D :=
      (mul_le_mul_of_nonneg_left (hMn _ (by linarith)) hT0.le).trans hpow2
    have hr : (B / thr) ^ 2 ≤ W ^ 2 * Λ₀ ^ 6 := by
      refine le_trans ?_ (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hW1))
      exact (pow_le_pow_right₀ hΛ1 (by decide : 2 ≤ 6)).trans (pow_le_pow_left₀ hΛ0 hΛ 6)
    apply (hb1 T σ B thr M (b p.1 p.2) Q hT hM1 hσ0 hthr0 hbB' hQ1 hQ2 hQ3).trans
    calc _ ≤ C1 * (16 ^ K * D * (W ^ 2 * Λ₀ ^ 6) + D * ((2 / η) * W) ^ 2 * Λ₀ ^ 6) := by
                gcongr
      _ = Bnd := by rw [hBnddef, hEdef, hΛ₀def]; ring
  -- counting the fibres
  have hcard : (P.card : ℝ) ≤ (J * (k + 1) : ℝ) * Bnd := by
    rw [Finset.card_eq_sum_card_fiberwise hfS]
    push_cast
    calc ∑ p ∈ Finset.range J ×ˢ Finset.range (k + 1), ((P.filter (fun ρ => f ρ = p)).card : ℝ)
        ≤ ∑ p ∈ Finset.range J ×ˢ Finset.range (k + 1), Bnd := Finset.sum_le_sum hfib
      _ = _ := by
          rw [Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range,
            nsmul_eq_mul]
          push_cast; ring
  have hWε : W ^ (12 * K + 39) ≤ T ^ ε := by
    rw [hWdef, ← Real.rpow_mul_natCast hT0.le]
    apply Real.rpow_le_rpow_of_exponent_le hT1
    push_cast
    have := mul_le_mul_of_nonneg_left (show (12 : ℝ) * K + 39 ≤ 100 * K by linarith) hη.le
    linarith
  have hBnd0 : 0 ≤ Bnd := by positivity
  calc (P.card : ℝ) ≤ (J * (k + 1) : ℝ) * Bnd := hcard
    _ ≤ (CJ * W) * (K + 1) * Bnd := by gcongr
    _ = CJ * (K + 1) * E * W ^ (12 * K + 39) * D := by rw [hBnddef]; ring
    _ ≤ CJ * (K + 1) * E * T ^ ε * D := by gcongr

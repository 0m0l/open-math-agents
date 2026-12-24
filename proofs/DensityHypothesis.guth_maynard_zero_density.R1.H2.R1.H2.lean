import OMAReductions.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R1
import Mathlib

/-!
# Zero-density bound for the Riemann zeta function on (9/10, 1]

Proves OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R1.H2:
for every ε > 0, N(σ, T) ≤ C * T ^ (3 * (1 - σ) / (3 * σ - 1) + ε)
uniformly for 9/10 < σ ≤ 1 and 2 ≤ T.

Proof structure:
1. Elementary Weyl subconvexity bound ‖ζ(1/2 + it)‖ ≤ C * (|t| + 2)^(1/6) * log(|t| + 2)
   via Kusmin-Landau, discrete van der Corput second-difference, and Weyl A-process.
2. Halasz-Weyl large values bound via Gaussian Mellin smoothing, pole subtraction (zetaReg),
   holomorphic line shift to Re w = 1/2, and Halasz duality with T0 subdivision.
3. Zero detection (detection), Type II elimination via Weyl subconvexity,
   Phragmen-Lindelof beta-shift, integer power raising to [T^(L_W(σ)), T^(U(σ))],
   and dyadic band summation.

Reuses and adapts Euler-Maclaurin, Jensen local zero count, Gaussian mollifier zero detection,
and zero-count box bookkeeping from merged R1.H1 (@jarrettbranch, @Oceanswave):
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/DensityHypothesis.guth_maynard_zero_density.R1.H1.lean
Also adapts divisor-count and Phragmen-Lindelof beta-shift structure from R2.H2.R1 (S. McColm):
Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/DensityHypothesis.guth_maynard_zero_density.R2.H2.R1.lean
-/

-- Step DensityHypothesis.guth_maynard_zero_density.R1.H2.R1.H2: hypothesis H2 of reduction DensityHypothesis.guth_maynard_zero_density.R1.H2.R1
-- Credit: @ordinarybob

namespace Ingham
open Finset Complex DensityHypothesis

def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ k : ℕ,
    (zeroCountOn riemannZeta
      {z : ℂ | 1/2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ k+1} : ℝ)
      ≤ A * Real.log (k+3)

def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ T : ℝ, 2 ≤ T →
    ∫ t in (0 : ℝ)..T, ‖riemannZeta (1 / 2 + Complex.I * t)‖ ^ 4 ≤ C * T * Real.log T ^ 4

def H3 : Prop :=
  ∀ η : ℝ, 0 < η → η ≤ 1 / 4 → ∃ C T₀ : ℝ, 0 < C ∧ ∀ X Y : ℝ, T₀ ≤ X → X ≤ Y →
    ∃ c : ℕ → ℂ, (∀ n, ‖c n‖ ≤ C * (ArithmeticFunction.sigma 0 n : ℝ)) ∧
    ∀ ρ : ℂ, riemannZeta ρ = 0 → 1 / 2 + η ≤ ρ.re → X ≤ ρ.im → Y ≤ ρ.im ^ 2 →
      1 ≤ ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y ^ (1 + η)⌋₊, c n * (n : ℂ) ^ (-ρ)‖ +
        C * Y ^ (1 / 2 - ρ.re) *
          ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
            ‖riemannZeta (1 / 2 + Complex.I * t) *
              ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
                ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * t))‖

def H4 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ) (b : ℕ → ℂ) (T₀ T : ℝ) (P : Finset ℝ), 1 ≤ T →
    (∀ x ∈ P, T₀ ≤ x ∧ x ≤ T₀ + T) →
    (∀ x ∈ P, ∀ y ∈ P, x ≠ y → 1 ≤ |x - y|) →
    ∑ x ∈ P, ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-(Complex.I * x))‖ ^ 2 ≤
      C * (T + N) * Real.log (N + 2) * ∑ n ∈ Finset.Icc 1 N, ‖b n‖ ^ 2
end Ingham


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


noncomputable def zetaReg (s : ℂ) : ℂ :=
  1 - s * ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))

theorem riemannZeta_eq_inv_add_zetaReg {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s = 1 / (s - 1) + zetaReg s := by
  have h := riemannZeta_eq_sum_add_div_sub_mul_integral (N := 1) le_rfl hs hs1
  simp only [Nat.cast_one, Finset.Icc_self, sum_singleton, Complex.one_cpow] at h
  unfold zetaReg
  rw [h]
  ring

theorem differentiableOn_zetaReg : DifferentiableOn ℂ zetaReg {s : ℂ | 0 < s.re} := by
  unfold zetaReg
  have hd : DifferentiableOn ℂ
      (fun s : ℂ ↦ ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)))
      {s : ℂ | 0 < s.re} := by
    simpa only [Nat.cast_one] using differentiableOn_sawtooth_integral (N := 1) le_rfl
  exact (differentiable_const (1 : ℂ)).differentiableOn.sub (differentiable_id.differentiableOn.mul hd)

theorem norm_zetaReg_le {s : ℂ} (hs : 0 < s.re) : ‖zetaReg s‖ ≤ 1 + ‖s‖ / s.re := by
  unfold zetaReg
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_mul]
  set I_saw : ℂ :=
    ∫ t in Set.Ioi (1 : ℝ), ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
  have hint_le : ‖I_saw‖ ≤ 1 / s.re := by
    have hdom : IntegrableOn (fun t : ℝ ↦ t ^ (-(s.re + 1))) (Set.Ioi (1 : ℝ)) :=
      integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
    have hle : ‖I_saw‖ ≤ ∫ t in Set.Ioi (1 : ℝ), t ^ (-(s.re + 1)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hint1 : IntegrableOn (fun t : ℝ ↦ ‖((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))‖)
          (Set.Ioi (1 : ℝ)) := by
        have h0 := (integrableOn_sawtooth_mul_cpow (N := 1) le_rfl hs).norm
        rw [Nat.cast_one] at h0
        exact h0
      refine setIntegral_mono_on hint1 hdom measurableSet_Ioi fun t ht ↦ ?_
      have ht_pos : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le ht_pos.le)),
        Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      simp only [neg_re, add_re, one_re]
      exact mul_le_of_le_one_left (Real.rpow_nonneg ht_pos.le _)
        (by linarith [Nat.lt_floor_add_one t])
    refine hle.trans_eq ?_
    rw [integral_Ioi_rpow_of_lt (by linarith) zero_lt_one, Real.one_rpow]
    have h1 : -(s.re + 1) + 1 = -s.re := by ring
    rw [h1]
    ring
  have hmul : ‖s‖ * ‖I_saw‖ ≤ ‖s‖ * (1 / s.re) := mul_le_mul_of_nonneg_left hint_le (norm_nonneg s)
  linarith [show ‖s‖ * (1 / s.re) = ‖s‖ / s.re by ring]

end RiemannZeta
end FourthMoment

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
theorem local_count : Ingham.H1 := by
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

namespace WeylSubconvexity

open Complex Real Filter Set Finset

noncomputable def e1 (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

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

noncomputable def cotWeight (θ : ℝ) : ℂ :=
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

noncomputable def Vfun (y : ℝ) : ℝ :=
  (1 / (2 * Real.sqrt π)) * ∫ u in Set.Ioi 0, Real.exp (-(Real.log y + u) ^ 2 / 4)

noncomputable def phi (x : ℝ) : ℝ := Real.exp (-x ^ 2 / 4) / (2 * Real.sqrt Real.pi)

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

noncomputable def Mx (N : ℕ) (s : ℂ) : ℂ :=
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

noncomputable def gfun (N : ℕ) (ρ : ℂ) (Y : ℝ) (w : ℂ) : ℂ :=
  riemannZeta (ρ + w) * Mx N (ρ + w) * (Y : ℂ) ^ w

noncomputable def Hfun (N : ℕ) (ρ : ℂ) (Y : ℝ) (w : ℂ) : ℂ :=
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

noncomputable def gco (N : ℕ) (k : ℕ) : ℂ :=
  if k ≤ N then ((ArithmeticFunction.moebius k : ℤ) : ℂ) else 0

noncomputable def aco (N : ℕ) : ℕ → ℂ := LSeries.convolution (1 : ℕ → ℂ) (gco N)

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

noncomputable def Gfun (N : ℕ) (t : ℝ) : ℝ :=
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

noncomputable def K0 : ℝ := ∫ v : ℝ, (1 + |v|) * Real.exp (-(1/2) * v ^ 2)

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

noncomputable def S2 : ℝ := ∑' i : ℕ, 1 / ((i : ℝ) + 1) ^ 2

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
theorem detection : Ingham.H3 := by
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

open Complex

namespace Ingham
open Finset Complex DensityHypothesis
-- Count with multiplicity and cover the strip by occupied unit boxes.
lemma bx_bdd (σ a b : ℝ) : Bornology.IsBounded ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ a b) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨|σ| + 1 + (|a| + |b|), fun z hz => ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨h1, h2, h3, h4⟩ := hz
  have e := Complex.norm_le_abs_re_add_abs_im z
  have e1 : |z.re| ≤ |σ| + 1 := abs_le.2 ⟨by linarith [neg_abs_le σ, abs_nonneg σ], by
    linarith [abs_nonneg σ]⟩
  have e2 : |z.im| ≤ |a| + |b| := abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b], by
    linarith [le_abs_self b, abs_nonneg a]⟩
  linarith

lemma fin_supp {S : Set ℂ} (hS : Bornology.IsBounded S) :
    (S ∩ Function.support (analyticOrderNatAt riemannZeta)).Finite :=
  hS.finite_riemannZeta_zeros.subset fun z hz => ⟨hz.1, by
    by_contra hn; exact hz.2 (Complex.analyticOrderNatAt_eq_zero_of_ne_zero hn)⟩

lemma zc_mono {S S' : Set ℂ} (h : S ⊆ S') (hS' : Bornology.IsBounded S') : (zeroCountOn riemannZeta) S ≤ (zeroCountOn riemannZeta) S' := by
  unfold zeroCountOn
  rw [finsum_mem_eq_sum _ (fin_supp (hS'.subset h)), finsum_mem_eq_sum _ (fin_supp hS')]
  apply sum_le_sum_of_subset
  intro z hz
  rw [Set.Finite.mem_toFinset] at hz ⊢
  exact ⟨h hz.1, hz.2⟩

lemma exists_zero {S : Set ℂ} (h : (zeroCountOn riemannZeta) S ≠ 0) : ∃ ρ ∈ S, riemannZeta ρ = 0 := by
  by_contra hne
  push Not at hne
  exact h (zeroCountOn_eq_zero_of_forall_ne_zero hne)

lemma zc_le_boxes {S : Set ℂ} {a b : ℝ} (ha : 0 ≤ a) (hS : Bornology.IsBounded S)
    (hSab : ∀ z ∈ S, a < z.im ∧ z.im ≤ b) :
    (zeroCountOn riemannZeta) S ≤ ∑ k ∈ Finset.Icc ⌊a⌋₊ ⌊b⌋₊, (zeroCountOn riemannZeta) (S ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1}) := by
  set B : ℕ → Set ℂ := fun k => S ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ k + 1} with hB
  set sp := Function.support (analyticOrderNatAt riemannZeta)
  set B' : ℕ → Set ℂ := fun k => B k ∩ sp with hB'
  have hcov : S ∩ sp ⊆ ⋃ k ∈ ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ), B' k := by
    intro z hz
    obtain ⟨h1, h2⟩ := hSab z hz.1
    have him : 0 < z.im := lt_of_le_of_lt ha h1
    have hc1 : 1 ≤ ⌈z.im⌉₊ := Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 him).ne'
    have hcast : ((⌈z.im⌉₊ - 1 : ℕ) : ℝ) = (⌈z.im⌉₊ : ℝ) - 1 := by
      rw [Nat.cast_sub hc1, Nat.cast_one]
    have hlt : ((⌈z.im⌉₊ - 1 : ℕ) : ℝ) < z.im := by
      rw [hcast]; linarith [Nat.ceil_lt_add_one him.le]
    have hle : z.im ≤ ((⌈z.im⌉₊ - 1 : ℕ) : ℝ) + 1 := by
      rw [hcast]; linarith [Nat.le_ceil z.im]
    refine Set.mem_iUnion₂.2 ⟨⌈z.im⌉₊ - 1, ?_, ⟨hz.1, hlt, hle⟩, hz.2⟩
    simp only [Finset.coe_Icc, Set.mem_Icc]
    constructor
    · have : (⌊a⌋₊ : ℝ) < ⌈z.im⌉₊ := by linarith [Nat.floor_le ha, Nat.le_ceil z.im]
      have : ⌊a⌋₊ < ⌈z.im⌉₊ := by exact_mod_cast this
      omega
    · exact Nat.le_floor (by linarith)
  have hU : ⋃ k ∈ ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ), B' k ⊆ S :=
    Set.iUnion₂_subset fun k _ => fun z hz => hz.1.1
  have hdisj : ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ).PairwiseDisjoint B' := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 fun z hzi hzj => ?_
    rcases Nat.lt_or_gt_of_ne hij with h | h
    · have : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
      linarith [hzi.1.2.2, hzj.1.2.1]
    · have : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
      linarith [hzj.1.2.2, hzi.1.2.1]
  calc (zeroCountOn riemannZeta) S = (zeroCountOn riemannZeta) (S ∩ sp) := (finsum_mem_inter_support _ _).symm
    _ ≤ (zeroCountOn riemannZeta) (⋃ k ∈ ((Finset.Icc ⌊a⌋₊ ⌊b⌋₊ : Finset ℕ) : Set ℕ), B' k) :=
        zc_mono hcov (hS.subset hU)
    _ = ∑ k ∈ Finset.Icc ⌊a⌋₊ ⌊b⌋₊, (zeroCountOn riemannZeta) (B' k) := by
      unfold zeroCountOn
      rw [finsum_mem_biUnion hdisj (Finset.finite_toSet _)
        (fun k _ => (fin_supp hS).subset fun z hz => ⟨hz.1.1, hz.2⟩), finsum_mem_coe_finset]
    _ = ∑ k ∈ Finset.Icc ⌊a⌋₊ ⌊b⌋₊, (zeroCountOn riemannZeta) (B k) :=
      sum_congr rfl fun k _ => finsum_mem_inter_support _ _

lemma count_split (σ T : ℝ) (hT : 0 ≤ T) :
    zetaZeroCount σ (2 * T) = zetaZeroCount σ T + (zeroCountOn riemannZeta) ((fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)) := by
  let A := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ T}
  let B := (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ T (2 * T)
  let C := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2 * T}
  have hC : C = A ∪ B := by
    ext z
    constructor
    · intro hz
      by_cases hzT : z.im ≤ T
      · exact Or.inl ⟨hz.1, hz.2.1, hz.2.2.1, hzT⟩
      · exact Or.inr ⟨hz.1, hz.2.1, lt_of_not_ge hzT, hz.2.2.2⟩
    · rintro (hz | hz)
      · exact ⟨hz.1, hz.2.1, hz.2.2.1, by linarith [hz.2.2.2]⟩
      · exact ⟨hz.1, hz.2.1, hT.trans_lt hz.2.2.1, hz.2.2.2⟩
  have hAB : Disjoint A B := Set.disjoint_left.mpr fun z ha hb =>
    (not_lt_of_ge ha.2.2.2) hb.2.2.1
  change (zeroCountOn riemannZeta) C = (zeroCountOn riemannZeta) A + (zeroCountOn riemannZeta) B
  unfold zeroCountOn
  rw [hC, finsum_mem_union' hAB (fin_supp (bx_bdd σ 0 T)) (fin_supp (bx_bdd σ T (2 * T)))]

lemma count_mono {σ τ T U : ℝ} (hσ : σ ≤ τ) (hT : T ≤ U) :
    zetaZeroCount τ T ≤ zetaZeroCount σ U :=
  zc_mono (S' := (fun (σ a b : ℝ) => ({z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ a < z.im ∧ z.im ≤ b} : Set ℂ)) σ 0 U) (fun _ hz => ⟨hσ.trans hz.1, hz.2.1, hz.2.2.1, hz.2.2.2.trans hT⟩)
    (bx_bdd σ 0 U)


end Ingham

namespace HalaszWeyl

open Complex Real Filter Set Finset MeasureTheory
open scoped Topology

/- ### 1. Gaussian Weight and Halasz Kernel -/

noncomputable def wGauss (M n : ℕ) : ℝ :=
  if n = 0 then 0 else Real.exp (-(Real.log ((n : ℝ) / (M : ℝ))) ^ 2 / 4) / (2 * Real.sqrt Real.pi)

lemma wGauss_nonneg (M n : ℕ) : 0 ≤ wGauss M n := by
  unfold wGauss
  split_ifs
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
  have hexp_ge : (3 / 4 : ℝ) ≤ Real.exp (-(Real.log ((n : ℝ) / (M : ℝ))) ^ 2 / 4) := by
    have hsq : -(1 / 4 : ℝ) ≤ -(Real.log ((n : ℝ) / (M : ℝ))) ^ 2 / 4 := by nlinarith
    have h1 : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
      have := Real.add_one_le_exp (-(1 / 4 : ℝ))
      linarith
    exact h1.trans (Real.exp_le_exp.mpr hsq)
  have hsqrt_pi_le : 2 * Real.sqrt Real.pi ≤ 4 := by
    have hpi4 : Real.sqrt Real.pi ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]
      linarith [Real.pi_lt_four]
    linarith
  unfold wGauss
  rw [if_neg hn0]
  calc (1 / 6 : ℝ) ≤ (3 / 4 : ℝ) / 4 := by norm_num
    _ ≤ Real.exp (-(Real.log ((n : ℝ) / (M : ℝ))) ^ 2 / 4) / (2 * Real.sqrt Real.pi) :=
        div_le_div₀ (by positivity) hexp_ge (by positivity) hsqrt_pi_le

lemma wGauss_le_inv_sq {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) :
    wGauss M n ≤ (M : ℝ) ^ 2 * Real.exp 4 / (n : ℝ) ^ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hpi : (1 : ℝ) ≤ 2 * Real.sqrt Real.pi := by
    have : (1 : ℝ) ≤ Real.sqrt Real.pi := by
      rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.pi_gt_three]
    linarith
  unfold wGauss
  rw [if_neg (by omega)]
  have hdiv : Real.exp (-(Real.log ((n : ℝ) / (M : ℝ))) ^ 2 / 4) / (2 * Real.sqrt Real.pi) ≤
      Real.exp (-(Real.log ((n : ℝ) / (M : ℝ))) ^ 2 / 4) :=
    div_le_self (Real.exp_pos _).le hpi
  refine hdiv.trans ?_
  set L := Real.log ((n : ℝ) / (M : ℝ))
  have hexp_le : Real.exp (-L ^ 2 / 4) ≤ Real.exp (4 - 2 * L) := by
    apply Real.exp_le_exp.mpr
    nlinarith [sq_nonneg (L - 4)]
  refine hexp_le.trans_eq ?_
  rw [Real.exp_sub, show (2 * L : ℝ) = Real.log (((n : ℝ) / (M : ℝ)) ^ 2) by
    rw [Real.log_pow]; ring, Real.exp_log (by positivity), div_pow]
  field_simp [hM_pos.ne', hn_pos.ne']

lemma summable_wGauss_mul (M : ℕ) (hM : 1 ≤ M) (τ : ℝ) :
    Summable (fun n : ℕ => ((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * (τ : ℂ)))) := by
  refine Summable.of_norm_bounded (g := fun n : ℕ => ((M : ℝ) ^ 2 * Real.exp 4) * (n : ℝ) ^ (-(2 : ℝ)))
    ((Real.summable_nat_rpow.mpr (by norm_num : (-(2 : ℝ)) < -1)).mul_left _) ?_
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [wGauss]
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (wGauss_nonneg M n),
      Complex.norm_natCast_cpow_of_pos hn]
    have hre : (-(Complex.I * (τ : ℂ))).re = 0 := by simp
    rw [hre, Real.rpow_zero, mul_one]
    have hbd := wGauss_le_inv_sq hM hn
    refine hbd.trans_eq ?_
    rw [Real.rpow_neg (Nat.cast_nonneg n), Real.rpow_two, div_eq_mul_inv]

noncomputable def HKernel (M : ℕ) (τ : ℝ) : ℂ :=
  ∑' n : ℕ, ((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * (τ : ℂ)))

/- ### 2. Mellin Representation of HKernel on Re(w) = 2 -/

lemma wGauss_term_mellin {M n : ℕ} (hM : 1 ≤ M) (hn : 1 ≤ n) (τ : ℝ) :
    ((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * (τ : ℂ))) =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ v : ℝ, (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ))) *
          (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I) *
          Complex.exp (((2 : ℂ) + (v : ℂ) * Complex.I) ^ 2) := by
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
      (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ))) *
        (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I) *
        Complex.exp (((2 : ℂ) + (v : ℂ) * Complex.I) ^ 2) =
      (n : ℂ) ^ (-(Complex.I * (τ : ℂ))) *
        Complex.exp (((2 : ℂ) + (v : ℂ) * Complex.I) ^ 2 - ((2 : ℂ) + (v : ℂ) * Complex.I) * (L : ℂ)) := by
    intro v
    rw [show -((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ)) =
        -(Complex.I * (τ : ℂ)) + -((2 : ℂ) + (v : ℂ) * Complex.I) by ring,
      Complex.cpow_add _ _ hn_ne]
    simp only [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hM_ne]
    rw [mul_assoc, mul_assoc, ← Complex.exp_add, ← Complex.exp_add, hL]
    congr 2
    ring
  simp_rw [hpoint]
  have hgl := H3Proof.gauss_line 2 L
  push_cast at hgl
  rw [integral_const_mul, hgl]
  unfold wGauss
  rw [if_neg (by omega)]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hsq_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hsq_mul : (Real.sqrt Real.pi : ℂ) * (Real.sqrt Real.pi : ℂ) = (Real.pi : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt Real.pi_pos.le
  rw [Complex.ofReal_div, Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [← hsq_mul]
  push_cast
  field_simp [hsq_ne]
  dsimp only [L]
  ring

lemma HKernel_eq_integral_re2 {M : ℕ} (hM : 1 ≤ M) (τ : ℝ) :
    HKernel M τ =
      (1 / (2 * (Real.pi : ℂ))) *
        ∫ v : ℝ, riemannZeta ((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ)) *
          (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I) *
          Complex.exp (((2 : ℂ) + (v : ℂ) * Complex.I) ^ 2) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  set φ : ℝ → ℂ := fun v =>
    (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I) * Complex.exp (((2 : ℂ) + (v : ℂ) * Complex.I) ^ 2)
  have hφ_cont : Continuous φ := by
    have hl : Continuous (fun v : ℝ => (2 : ℂ) + (v : ℂ) * Complex.I) := by fun_prop
    exact (hl.const_cpow (Or.inl hM_ne)).mul (Complex.continuous_exp.comp (hl.pow 2))
  have hφ_norm : ∀ v : ℝ, ‖φ v‖ = (M : ℝ) ^ 2 * Real.exp 4 * Real.exp (-v ^ 2) := by
    intro v
    dsimp [φ]
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hM, H3Proof.norm_cexp_sq]
    have hr : ((2 : ℂ) + (v : ℂ) * Complex.I).re = 2 := by simp
    have hi : ((2 : ℂ) + (v : ℂ) * Complex.I).im = v := by simp
    rw [hr, hi, Real.rpow_two, show (2 : ℝ) ^ 2 - v ^ 2 = 4 + (-v ^ 2) by ring, Real.exp_add]
    ring
  have hφ_int : Integrable φ := by
    have hdom : Integrable (fun v : ℝ => (M : ℝ) ^ 2 * Real.exp 4 * Real.exp (-v ^ 2)) := by
      have h := (integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos).const_mul ((M : ℝ) ^ 2 * Real.exp 4)
      simpa using h
    exact hdom.mono' hφ_cont.aestronglyMeasurable (Eventually.of_forall fun v => le_of_eq (hφ_norm v))
  set fn : ℕ → ℝ → ℂ := fun n v =>
    if n = 0 then 0 else (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ))) * φ v
  have hfn_norm : ∀ n v, ‖fn n v‖ = (if n = 0 then 0 else (n : ℝ) ^ (-(2 : ℝ))) * ‖φ v‖ := by
    intro n v
    dsimp [fn]
    split_ifs with h0
    · simp
    · have hn : 0 < n := Nat.pos_of_ne_zero h0
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn]
      have hre : (-((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ))).re = -2 := by simp
      rw [hre]
  have hfn_int : ∀ n, Integrable (fn n) := by
    intro n
    by_cases h0 : n = 0
    · have : fn n = 0 := by ext v; simp [fn, h0]
      rw [this]; exact integrable_zero _ _ _
    · have hcont : Continuous (fn n) := by
        have hEq : fn n = fun v : ℝ => (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ))) * φ v := by
          ext v; simp [fn, h0]
        rw [hEq]
        have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr h0
        have hl : Continuous (fun v : ℝ => -((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ))) := by fun_prop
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
    split_ifs with h0
    · positivity
    · exact le_rfl
  have hpt : ∀ v : ℝ, riemannZeta ((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ)) * φ v =
      ∑' n : ℕ, fn n v := by
    intro v
    have hre : 1 < ((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ)).re := by simp
    rw [← LSeries_one_eq_riemannZeta hre]
    unfold LSeries
    rw [← tsum_mul_right]
    refine tsum_congr fun n => ?_
    dsimp [fn]
    rcases eq_or_ne n 0 with rfl | h0
    · simp [LSeries.term]
    · simp only [LSeries.term, h0, ↓reduceIte, Pi.one_apply, div_eq_mul_inv, one_mul, ← Complex.cpow_neg]
  have hswap : ∫ v : ℝ, riemannZeta ((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ)) * φ v =
      ∑' n : ℕ, ∫ v : ℝ, fn n v := by
    simp_rw [hpt]
    refine MeasureTheory.integral_tsum (fun n => (hfn_int n).aestronglyMeasurable) ?_
    have heq : (∑' n : ℕ, ∫⁻ v : ℝ, ‖fn n v‖ₑ) = ENNReal.ofReal (∑' n : ℕ, ∫ v : ℝ, ‖fn n v‖) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n => integral_nonneg fun _ => norm_nonneg _) hsumm_int]
      exact tsum_congr fun n => (ofReal_integral_norm_eq_lintegral_enorm (hfn_int n)).symm
    rw [heq]
    exact ENNReal.ofReal_ne_top
  have hstep : ∀ n : ℕ,
      ((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * (τ : ℂ))) =
        (1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ, fn n v := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [wGauss, fn]
    · have hne : n ≠ 0 := by omega
      have hfn_eq : fn n = fun v : ℝ =>
          (n : ℂ) ^ (-((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ))) *
            (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I) *
            Complex.exp (((2 : ℂ) + (v : ℂ) * Complex.I) ^ 2) := by
        ext v; dsimp [fn, φ]; rw [if_neg hne]; ring
      rw [hfn_eq]
      exact wGauss_term_mellin hM hn τ
  unfold HKernel
  simp_rw [hstep]
  rw [tsum_mul_left, ← hswap]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp [φ]; ring

/- ### 3. Exact Bound on the Pole Integral (No Contour Shift Needed) -/

lemma norm_pole_integral_le {M : ℕ} (hM : 1 ≤ M) (τ : ℝ) :
    ‖(1 / (2 * (Real.pi : ℂ))) *
      ∫ v : ℝ, (1 / ((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ) - 1)) *
        (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I) *
        Complex.exp (((2 : ℂ) + (v : ℂ) * Complex.I) ^ 2)‖ ≤
      Real.exp 1 * (M : ℝ) * Real.exp (-τ ^ 2) + 1 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  set α : ℂ := (1 : ℂ) - Complex.I * (τ : ℂ)
  -- Express 1/(w + I*τ - 1) as Laplace integral over u ∈ (0, ∞)
  have hstep1 : ∀ v : ℝ,
      (1 / ((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ) - 1)) *
        (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I) *
        Complex.exp (((2 : ℂ) + (v : ℂ) * Complex.I) ^ 2) =
      ∫ u : ℝ in Set.Ioi 0,
        Complex.exp (α * (u : ℂ)) *
          Complex.exp (((2 : ℂ) + (v : ℂ) * Complex.I) ^ 2 -
            ((2 : ℂ) + (v : ℂ) * Complex.I) * (((u - Real.log (M : ℝ) : ℝ) : ℂ))) := by
    intro v
    have hre : 0 < ((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ) - 1).re := by
      simp
    rw [← H3Proof.inv_eq_laplace hre, mul_assoc, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    rw [Complex.cpow_def_of_ne_zero hM_ne, ← Complex.ofReal_natCast,
      ← Complex.ofReal_log hM_pos.le, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    dsimp [α]
    push_cast
    ring
  simp_rw [hstep1]
  -- Fubini joint integrability on ℝ × (0, ∞)
  have hjoint : Integrable
      (fun p : ℝ × ℝ => Complex.exp (α * (p.2 : ℂ)) *
        Complex.exp (((2 : ℂ) + (p.1 : ℂ) * Complex.I) ^ 2 -
          ((2 : ℂ) + (p.1 : ℂ) * Complex.I) * (((p.2 - Real.log (M : ℝ) : ℝ) : ℂ))))
      (volume.prod (volume.restrict (Set.Ioi (0 : ℝ)))) := by
    have hf : Integrable (fun v : ℝ => ((M : ℝ) ^ 2 * Real.exp 4) * Real.exp (-v ^ 2)) volume := by
      have := (integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos).const_mul ((M : ℝ) ^ 2 * Real.exp 4)
      simpa using this
    have hg : Integrable (fun u : ℝ => Real.exp (-u)) (volume.restrict (Set.Ioi (0 : ℝ))) := by
      exact (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).congr
        (Eventually.of_forall fun u => by dsimp only; rw [neg_one_mul])
    refine (hf.mul_prod hg).mono' (by fun_prop) (Eventually.of_forall fun p => ?_)
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
    have hre1 : (α * (p.2 : ℂ)).re = p.2 := by simp [α]
    have hre2 : (((2 : ℂ) + (p.1 : ℂ) * Complex.I) ^ 2 -
        ((2 : ℂ) + (p.1 : ℂ) * Complex.I) * (((p.2 - Real.log (M : ℝ) : ℝ) : ℂ))).re =
        4 - p.1 ^ 2 - 2 * (p.2 - Real.log (M : ℝ)) := by
      set r : ℝ := p.2 - Real.log (M : ℝ)
      simp only [sq, Complex.sub_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.add_im, Complex.mul_im,
        Complex.re_ofNat, Complex.im_ofNat]
      ring
    rw [hre1, hre2]
    have hlogM : (M : ℝ) ^ 2 = Real.exp (2 * Real.log (M : ℝ)) := by
      rw [show (2 * Real.log (M : ℝ) : ℝ) = Real.log ((M : ℝ) ^ 2) by rw [Real.log_pow]; ring,
        Real.exp_log (by positivity)]
    exact le_of_eq (by
      rw [hlogM, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 1; ring)
  rw [integral_integral_swap hjoint]
  have hinner : ∀ u : ℝ,
      ∫ v : ℝ, Complex.exp (α * (u : ℂ)) *
        Complex.exp (((2 : ℂ) + (v : ℂ) * Complex.I) ^ 2 -
          ((2 : ℂ) + (v : ℂ) * Complex.I) * (((u - Real.log (M : ℝ) : ℝ) : ℂ))) =
      (Real.sqrt Real.pi : ℂ) *
        (Complex.exp (α * (u : ℂ)) * Complex.exp (-(((u - Real.log (M : ℝ) : ℝ) : ℂ)) ^ 2 / 4)) := by
    intro u
    have hgl := H3Proof.gauss_line 2 (u - Real.log (M : ℝ))
    rw [Complex.ofReal_ofNat] at hgl
    rw [integral_const_mul, hgl]
    ring
  simp_rw [hinner]
  rw [integral_const_mul]
  -- Shift u = y + log M so ∫_{u > 0} becomes M^α * ∫_{y > -log M}
  set g : ℝ → ℂ := fun y => Complex.exp (α * (y : ℂ) - (y : ℂ) ^ 2 / 4)
  have hshift : ∫ u : ℝ in Set.Ioi 0,
      Complex.exp (α * (u : ℂ)) * Complex.exp (-(((u - Real.log (M : ℝ) : ℝ) : ℂ)) ^ 2 / 4) =
      Complex.exp (α * (Real.log (M : ℝ) : ℂ)) * ∫ y : ℝ in Set.Ioi (-Real.log (M : ℝ)), g y := by
    have hrew : ∀ u : ℝ,
        Complex.exp (α * (u : ℂ)) * Complex.exp (-(((u - Real.log (M : ℝ) : ℝ) : ℂ)) ^ 2 / 4) =
        Complex.exp (α * (Real.log (M : ℝ) : ℂ)) * g (u - Real.log (M : ℝ)) := by
      intro u
      dsimp [g]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hrew]
    rw [integral_const_mul]
    congr 1
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
      ← integral_add_right_eq_self (μ := volume) (fun y => (Set.Ioi (-Real.log (M : ℝ))).indicator g y)
        (-Real.log (M : ℝ))]
    congr 1; ext u
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem (show u ∈ Set.Ioi (0 : ℝ) from hu),
        Set.indicator_of_mem (show u + -Real.log (M : ℝ) ∈ Set.Ioi (-Real.log (M : ℝ)) by simp [hu]),
        sub_eq_add_neg]
    · rw [Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu),
        Set.indicator_of_notMem (show u + -Real.log (M : ℝ) ∉ Set.Ioi (-Real.log (M : ℝ)) by simpa using hu)]
  rw [hshift]
  -- Integrability of g on ℝ
  have hg_norm : ∀ y : ℝ, ‖g y‖ = Real.exp (y - y ^ 2 / 4) := by
    intro y; dsimp [g]; rw [Complex.norm_exp]; congr 1
    have h1 : (α * (y : ℂ)).re = y := by simp [α]
    have h2 : ((y : ℂ) ^ 2 / 4).re = y ^ 2 / 4 := by
      rw [← Complex.ofReal_pow, show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_div,
        Complex.ofReal_re]
    rw [Complex.sub_re, h1, h2]
  have hg_int : Integrable g := by
    have hdom : Integrable (fun y : ℝ => Real.exp 2 * Real.exp (-(1 / 8 : ℝ) * y ^ 2)) :=
      (integrable_exp_neg_mul_sq (b := (1 / 8 : ℝ)) (by norm_num)).const_mul (Real.exp 2)
    refine hdom.mono' (by fun_prop) (Eventually.of_forall fun y => ?_)
    rw [hg_norm, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (y - 4)])
  -- Split ∫_{Ioi (-log M)} g = (∫ g) - ∫_{Iic (-log M)} g
  have hsplit : ∫ y : ℝ in Set.Ioi (-Real.log (M : ℝ)), g y =
      (∫ y : ℝ, g y) - ∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), g y := by
    have h := intervalIntegral.integral_Iic_add_Ioi (b := -Real.log (M : ℝ))
      hg_int.integrableOn hg_int.integrableOn
    exact eq_sub_of_add_eq' h
  -- Evaluate full integral ∫ g = 2 * √π * exp(α^2)
  have hfull : ∫ y : ℝ, g y = (2 * Real.sqrt Real.pi : ℂ) * Complex.exp (α ^ 2) := by
    have hrew : g = fun y : ℝ => Complex.exp ((-(1 / 4 : ℂ)) * (y : ℂ) ^ 2 + α * (y : ℂ) + 0) := by
      ext y; dsimp [g]; congr 1; ring
    rw [hrew, integral_cexp_quadratic (by norm_num : (-(1 / 4 : ℂ)).re < 0)]
    have hsq : ((Real.pi : ℂ) / -(-(1 / 4 : ℂ))) ^ (1 / 2 : ℂ) = (2 * Real.sqrt Real.pi : ℂ) := by
      have h4pi : (4 * Real.pi : ℝ) ^ (1 / 2 : ℝ) = 2 * Real.sqrt Real.pi := by
        rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num)]
        have h4 : Real.sqrt 4 = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4]
      rw [neg_neg, show (Real.pi : ℂ) / (1 / 4 : ℂ) = (((4 * Real.pi : ℝ) : ℂ)) by push_cast; ring,
        show (1 / 2 : ℂ) = (((1 / 2 : ℝ) : ℂ)) by push_cast; ring,
        ← Complex.ofReal_cpow (by positivity), h4pi]
      push_cast; ring
    rw [hsq]
    congr 1; congr 1; ring
  -- Bound tail integral ‖∫_{Iic (-log M)} g‖ ≤ (1 / M) * 2 * √π
  have htail : ‖∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), g y‖ ≤ (1 / (M : ℝ)) * (2 * Real.sqrt Real.pi) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have hdom_int : Integrable (fun y : ℝ => (1 / (M : ℝ)) * Real.exp (-y ^ 2 / 4)) :=
      H3Proof.integrable_gauss4.const_mul (1 / (M : ℝ))
    have hmono : ∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), ‖g y‖ ≤
        ∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), (1 / (M : ℝ)) * Real.exp (-y ^ 2 / 4) := by
      refine setIntegral_mono_on hg_int.norm.integrableOn hdom_int.integrableOn measurableSet_Iic
        fun y hy => ?_
      rw [hg_norm, show y - y ^ 2 / 4 = y + (-y ^ 2 / 4) by ring, Real.exp_add]
      have hy_le : y ≤ -Real.log (M : ℝ) := hy
      have hexp_y : Real.exp y ≤ 1 / (M : ℝ) := by
        calc Real.exp y ≤ Real.exp (-Real.log (M : ℝ)) := Real.exp_le_exp.mpr hy_le
          _ = 1 / (M : ℝ) := by rw [Real.exp_neg, Real.exp_log hM_pos, one_div]
      exact mul_le_mul_of_nonneg_right hexp_y (Real.exp_pos _).le
    refine hmono.trans ?_
    calc ∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), (1 / (M : ℝ)) * Real.exp (-y ^ 2 / 4)
        ≤ ∫ y : ℝ, (1 / (M : ℝ)) * Real.exp (-y ^ 2 / 4) :=
          setIntegral_le_integral hdom_int (Eventually.of_forall fun y => by positivity)
      _ = (1 / (M : ℝ)) * (2 * Real.sqrt Real.pi) := by
          rw [integral_const_mul, H3Proof.integral_gauss4]
  -- Combine full + tail norms
  have hM_norm : ‖Complex.exp (α * (Real.log (M : ℝ) : ℂ))‖ = (M : ℝ) := by
    rw [Complex.norm_exp]
    have hre : (α * (Real.log (M : ℝ) : ℂ)).re = Real.log (M : ℝ) := by
      set r : ℝ := Real.log (M : ℝ)
      simp only [α, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.sub_im, Complex.one_im, Complex.mul_im]
      ring
    rw [hre, Real.exp_log hM_pos]
  have hα2_norm : ‖Complex.exp (α ^ 2)‖ = Real.exp 1 * Real.exp (-τ ^ 2) := by
    rw [Complex.norm_exp]
    have hre : (α ^ 2).re = 1 + (-τ ^ 2) := by
      dsimp [α]; simp [sq, Complex.mul_re]; ring
    rw [hre, Real.exp_add]
  have hpref : ‖(1 / (2 * (Real.pi : ℂ))) * ((Real.sqrt Real.pi : ℂ) *
      Complex.exp (α * (Real.log (M : ℝ) : ℂ)))‖ = (M : ℝ) / (2 * Real.sqrt Real.pi) := by
    rw [norm_mul, norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, abs_of_pos (Real.sqrt_pos.mpr Real.pi_pos), hM_norm]
    have hsq_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hsq2 : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
    field_simp [Real.pi_pos.ne', hsq_pos.ne']
    linarith
  have hrearr : (1 / (2 * (Real.pi : ℂ))) *
      ((Real.sqrt Real.pi : ℂ) *
        (Complex.exp (α * (Real.log (M : ℝ) : ℂ)) * ∫ y : ℝ in Set.Ioi (-Real.log (M : ℝ)), g y)) =
      ((1 / (2 * (Real.pi : ℂ))) * ((Real.sqrt Real.pi : ℂ) *
        Complex.exp (α * (Real.log (M : ℝ) : ℂ)))) *
      ∫ y : ℝ in Set.Ioi (-Real.log (M : ℝ)), g y := by ring
  rw [hrearr, norm_mul, hpref, hsplit]
  have htri : ‖(∫ y : ℝ, g y) - ∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), g y‖ ≤
      (2 * Real.sqrt Real.pi) * (Real.exp 1 * Real.exp (-τ ^ 2)) +
      (1 / (M : ℝ)) * (2 * Real.sqrt Real.pi) := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ htail)
    rw [hfull, norm_mul, hα2_norm]
    have h2sq : ‖(2 * Real.sqrt Real.pi : ℂ)‖ = 2 * Real.sqrt Real.pi := by
      rw [show (2 * Real.sqrt Real.pi : ℂ) = ((2 * Real.sqrt Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [h2sq]
  have hsq_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  calc (M : ℝ) / (2 * Real.sqrt Real.pi) *
        ‖(∫ y : ℝ, g y) - ∫ y : ℝ in Set.Iic (-Real.log (M : ℝ)), g y‖
      ≤ (M : ℝ) / (2 * Real.sqrt Real.pi) *
        ((2 * Real.sqrt Real.pi) * (Real.exp 1 * Real.exp (-τ ^ 2)) +
          (1 / (M : ℝ)) * (2 * Real.sqrt Real.pi)) :=
        mul_le_mul_of_nonneg_left htri (by positivity)
    _ = Real.exp 1 * (M : ℝ) * Real.exp (-τ ^ 2) + 1 := by
        field_simp [hM_pos.ne', hsq_pos.ne']

/- ### 4. Holomorphic Line Shift & Weyl Bound for HKernel -/

lemma shift_line_holomorphic (f : ℂ → ℂ) (xl xr : ℝ) (hlr : xl ≤ xr)
    (hdiff : ∀ w : ℂ, xl ≤ w.re → w.re ≤ xr → DifferentiableAt ℂ f w)
    (hR : Integrable (fun v : ℝ => f ((xr : ℂ) + (v : ℂ) * Complex.I)))
    (hL : Integrable (fun v : ℝ => f ((xl : ℂ) + (v : ℂ) * Complex.I)))
    (htop : Tendsto (fun T : ℝ => ∫ x in xl..xr, f ((x : ℂ) + (T : ℂ) * Complex.I)) atTop (𝓝 0))
    (hbot : Tendsto (fun T : ℝ => ∫ x in xl..xr, f ((x : ℂ) + (T : ℂ) * Complex.I)) atBot (𝓝 0)) :
    ∫ v : ℝ, f ((xr : ℂ) + (v : ℂ) * Complex.I) = ∫ v : ℝ, f ((xl : ℂ) + (v : ℂ) * Complex.I) := by
  set D : ℝ → ℂ := fun y => f ((xr : ℂ) + (y : ℂ) * Complex.I) - f ((xl : ℂ) + (y : ℂ) * Complex.I)
  have hDi : Integrable D := hR.sub hL
  have hrect : ∀ T : ℝ, 0 ≤ T →
      Complex.I * ∫ y in (-T)..T, D y =
        (∫ x in xl..xr, f ((x : ℂ) + (T : ℂ) * Complex.I)) -
          ∫ x in xl..xr, f ((x : ℂ) + ((-T : ℝ) : ℂ) * Complex.I) := by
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
  have h1 : Tendsto (fun T : ℝ => Complex.I * ∫ y in (-T)..T, D y) atTop
      (𝓝 (Complex.I * ∫ v : ℝ, D v)) :=
    (intervalIntegral_tendsto_integral hDi tendsto_neg_atTop_atBot tendsto_id).const_mul Complex.I
  have h2 : Tendsto (fun T : ℝ => Complex.I * ∫ y in (-T)..T, D y) atTop (𝓝 (0 - 0)) := by
    refine (htop.sub (hbot.comp tendsto_neg_atTop_atBot)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    exact (hrect T hT).symm
  have hzero : Complex.I * ∫ v : ℝ, D v = 0 := by
    have := tendsto_nhds_unique h1 h2
    simpa using this
  have hDz : ∫ v : ℝ, D v = 0 := (mul_eq_zero.mp hzero).resolve_left Complex.I_ne_zero
  rw [integral_sub hR hL] at hDz
  exact sub_eq_zero.mp hDz

theorem HKernel_weyl_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (τ : ℝ), 1 ≤ M →
      ‖HKernel M τ‖ ≤
        C * ((M : ℝ) * Real.exp (-τ ^ 2) +
          (M : ℝ) ^ (1 / 2 : ℝ) * (|τ| + 2) ^ (1 / 6 : ℝ) * Real.log (|τ| + 2)) := by
  obtain ⟨CW, hCW_pos, hCW⟩ := WeylSubconvexity.weyl_subconvexity
  -- Gaussian integral constant ∫ (|v| + 2)^2 * exp(-v^2) dv
  have hv_int : Integrable (fun v : ℝ => (|v| + 2) ^ 2 * Real.exp (-v ^ 2)) := by
    have h0 : Integrable (fun v : ℝ => Real.exp (-v ^ 2)) := by
      simpa using integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos
    have h1 : Integrable (fun v : ℝ => |v| * Real.exp (-v ^ 2)) := by
      have := (integrable_mul_exp_neg_mul_sq (b := (1 : ℝ)) one_pos).norm
      refine this.congr (Eventually.of_forall fun v => ?_)
      simp [norm_mul, abs_of_pos (Real.exp_pos _)]
    have h2 : Integrable (fun v : ℝ => v ^ 2 * Real.exp (-v ^ 2)) := by
      have hdom : Integrable (fun v : ℝ => 4 * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) :=
        (integrable_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num)).const_mul 4
      refine hdom.mono' (by fun_prop) (Eventually.of_forall fun v => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hexp : (1 / 2 : ℝ) * v ^ 2 ≤ Real.exp ((1 / 2 : ℝ) * v ^ 2) := by
        linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * v ^ 2)]
      have hsplit : Real.exp (-v ^ 2) = Real.exp (-(1 / 2 : ℝ) * v ^ 2) * Real.exp (-(1 / 2 : ℝ) * v ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hsplit]
      have hprod : v ^ 2 * Real.exp (-(1 / 2 : ℝ) * v ^ 2) ≤ 2 := by
        have h1 : (1 / 2 : ℝ) * v ^ 2 * Real.exp (-(1 / 2 : ℝ) * v ^ 2) ≤ 1 := by
          rw [show -(1 / 2 : ℝ) * v ^ 2 = -((1 / 2 : ℝ) * v ^ 2) by ring, Real.exp_neg,
            ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
          exact hexp
        linarith
      nlinarith [Real.exp_pos (-(1 / 2 : ℝ) * v ^ 2)]
    refine ((h2.add (h1.const_mul 4)).add (h0.const_mul 4)).congr (Eventually.of_forall fun v => ?_)
    simp only [Pi.add_apply]
    have hsq : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
    rw [hsq]; ring
  set J : ℝ := ∫ v : ℝ, (|v| + 2) ^ 2 * Real.exp (-v ^ 2)
  have hJ_nn : 0 ≤ J := integral_nonneg fun v => by positivity
  set C : ℝ := max (Real.exp 1 + 1) (2 + (CW + 4) * 3 * Real.exp (1 / 4) * J + 1)
  refine ⟨C, by positivity, fun M τ hM => ?_⟩
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  rw [HKernel_eq_integral_re2 hM τ]
  -- Split ζ(2 + v*I + I*τ) = 1/(2 + v*I + I*τ - 1) + zetaReg(2 + v*I + I*τ)
  set F : ℂ → ℂ := fun w =>
    RiemannZeta.zetaReg (w + Complex.I * (τ : ℂ)) * (M : ℂ) ^ w * Complex.exp (w ^ 2)
  set P : ℝ → ℂ := fun v =>
    (1 / ((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ) - 1)) *
      (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I) *
      Complex.exp (((2 : ℂ) + (v : ℂ) * Complex.I) ^ 2)
  have hsplit_fn : ∀ v : ℝ,
      riemannZeta ((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ)) *
        (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I) *
        Complex.exp (((2 : ℂ) + (v : ℂ) * Complex.I) ^ 2) =
      P v + F ((2 : ℂ) + (v : ℂ) * Complex.I) := by
    intro v
    have hre : 0 < ((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ)).re := by simp
    have hne1 : (2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ) ≠ 1 := by
      intro h; have := congrArg Complex.re h; simp at this
    rw [RiemannZeta.riemannZeta_eq_inv_add_zetaReg hre hne1]
    dsimp [P, F]; ring
  -- Integrability of P on ℝ
  have hP_int : Integrable P := by
    have hcont : Continuous P := by
      have hl : Continuous (fun v : ℝ => (2 : ℂ) + (v : ℂ) * Complex.I) := by fun_prop
      have hden : ∀ v : ℝ, (2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ) - 1 ≠ 0 := by
        intro v h; have := congrArg Complex.re h; simp at this; norm_num at this
      exact ((continuous_const.div (by fun_prop) hden).mul
        (hl.const_cpow (Or.inl hM_ne))).mul (Complex.continuous_exp.comp (hl.pow 2))
    have hdom : Integrable (fun v : ℝ => (M : ℝ) ^ 2 * Real.exp 4 * Real.exp (-v ^ 2)) := by
      simpa using (integrable_exp_neg_mul_sq (b := (1 : ℝ)) one_pos).const_mul ((M : ℝ) ^ 2 * Real.exp 4)
    refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun v => ?_)
    dsimp [P]
    rw [norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hM,
      H3Proof.norm_cexp_sq]
    have hge1 : (1 : ℝ) ≤ ‖(2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ) - 1‖ := by
      have := Complex.abs_re_le_norm ((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ) - 1)
      have hr : ((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ) - 1).re = 1 := by simp; norm_num
      rw [hr, abs_one] at this; exact this
    have hdiv1 : 1 / ‖(2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ) - 1‖ ≤ 1 :=
      (div_le_one (by linarith)).mpr hge1
    have hr : ((2 : ℂ) + (v : ℂ) * Complex.I).re = 2 := by simp
    have hi : ((2 : ℂ) + (v : ℂ) * Complex.I).im = v := by simp
    rw [hr, hi, Real.rpow_two, show (2 : ℝ) ^ 2 - v ^ 2 = 4 + (-v ^ 2) by ring, Real.exp_add]
    have hnn : 0 ≤ (M : ℝ) ^ 2 * (Real.exp 4 * Real.exp (-v ^ 2)) := by positivity
    nlinarith
  -- Differentiability & uniform strip bound for F on 1/2 ≤ Re(w) ≤ 2
  have hF_diff : ∀ w : ℂ, 1 / 2 ≤ w.re → w.re ≤ 2 → DifferentiableAt ℂ F w := by
    intro w hw1 _
    have hre : 0 < (w + Complex.I * (τ : ℂ)).re := by simp; linarith
    have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hdz : DifferentiableAt ℂ RiemannZeta.zetaReg (w + Complex.I * (τ : ℂ)) :=
      RiemannZeta.differentiableOn_zetaReg.differentiableAt (hopen.mem_nhds hre)
    have h1 : DifferentiableAt ℂ (fun z : ℂ => RiemannZeta.zetaReg (z + Complex.I * (τ : ℂ))) w :=
      DifferentiableAt.comp (g := RiemannZeta.zetaReg) w hdz
        (differentiableAt_id.add (differentiableAt_const _))
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (M : ℂ) ^ z) w :=
      differentiableAt_id.const_cpow (Or.inl hM_ne)
    have h3 : DifferentiableAt ℂ (fun z : ℂ => Complex.exp (z ^ 2)) w :=
      Complex.differentiableAt_exp.comp w (differentiableAt_id.pow 2)
    exact (h1.mul h2).mul h3
  have hF_strip : ∀ x y : ℝ, 1 / 2 ≤ x → x ≤ 2 →
      ‖F ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤
        (5 + 2 * |τ|) * (M : ℝ) ^ 2 * Real.exp 4 * ((1 + |y|) * Real.exp (-y ^ 2)) := by
    intro x y hx1 hx2
    dsimp [F]
    rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hM, H3Proof.norm_cexp_sq]
    have hre : ((x : ℂ) + (y : ℂ) * Complex.I).re = x := by simp
    have him : ((x : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [hre, him]
    have hsre : (((x : ℂ) + (y : ℂ) * Complex.I) + Complex.I * (τ : ℂ)).re = x := by simp
    have hsim : (((x : ℂ) + (y : ℂ) * Complex.I) + Complex.I * (τ : ℂ)).im = y + τ := by simp
    have hz := RiemannZeta.norm_zetaReg_le (s := (x : ℂ) + (y : ℂ) * Complex.I + Complex.I * (τ : ℂ))
      (by rw [hsre]; linarith)
    rw [hsre] at hz
    have hns : ‖(x : ℂ) + (y : ℂ) * Complex.I + Complex.I * (τ : ℂ)‖ ≤ 2 + |y| + |τ| := by
      have := Complex.norm_le_abs_re_add_abs_im ((x : ℂ) + (y : ℂ) * Complex.I + Complex.I * (τ : ℂ))
      rw [hsre, hsim, abs_of_pos (by linarith)] at this
      have habs : |y + τ| ≤ |y| + |τ| := abs_add_le y τ
      linarith
    have hz_le : ‖RiemannZeta.zetaReg ((x : ℂ) + (y : ℂ) * Complex.I + Complex.I * (τ : ℂ))‖ ≤
        (5 + 2 * |τ|) * (1 + |y|) := by
      have hdiv : ‖(x : ℂ) + (y : ℂ) * Complex.I + Complex.I * (τ : ℂ)‖ / x ≤ 2 * (2 + |y| + |τ|) := by
        calc ‖(x : ℂ) + (y : ℂ) * Complex.I + Complex.I * (τ : ℂ)‖ / x
            ≤ (2 + |y| + |τ|) / (1 / 2) :=
              div_le_div₀ (by positivity) hns (by norm_num) hx1
          _ = 2 * (2 + |y| + |τ|) := by ring
      nlinarith [abs_nonneg τ, abs_nonneg y]
    have hMx : (M : ℝ) ^ x ≤ (M : ℝ) ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) hx2
    have hexp : Real.exp (x ^ 2 - y ^ 2) ≤ Real.exp 4 * Real.exp (-y ^ 2) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr; nlinarith
    calc ‖RiemannZeta.zetaReg ((x : ℂ) + (y : ℂ) * Complex.I + Complex.I * (τ : ℂ))‖ *
          (M : ℝ) ^ x * Real.exp (x ^ 2 - y ^ 2)
        ≤ ((5 + 2 * |τ|) * (1 + |y|)) * (M : ℝ) ^ 2 * (Real.exp 4 * Real.exp (-y ^ 2)) := by
          gcongr
      _ = _ := by ring
  have hF_line_int : ∀ x : ℝ, 1 / 2 ≤ x → x ≤ 2 →
      Integrable (fun v : ℝ => F ((x : ℂ) + (v : ℂ) * Complex.I)) := by
    intro x hx1 hx2
    have hcont : Continuous (fun v : ℝ => F ((x : ℂ) + (v : ℂ) * Complex.I)) :=
      continuous_iff_continuousAt.mpr fun v =>
        ContinuousAt.comp (g := F) (f := fun u : ℝ => (x : ℂ) + (u : ℂ) * Complex.I)
          (hF_diff ((x : ℂ) + (v : ℂ) * Complex.I) (by simp; linarith) (by simp; exact hx2)).continuousAt
          (by fun_prop)
    exact (H3Proof.integrable_pg1.const_mul ((5 + 2 * |τ|) * (M : ℝ) ^ 2 * Real.exp 4)).mono'
      hcont.aestronglyMeasurable (Eventually.of_forall fun v => hF_strip x v hx1 hx2)
  have hF_horiz : ∀ (l : Filter ℝ), Tendsto (fun T : ℝ => |T|) l atTop →
      Tendsto (fun T : ℝ => ∫ x in (1 / 2 : ℝ)..(2 : ℝ), F ((x : ℂ) + (T : ℂ) * Complex.I)) l (𝓝 0) := by
    intro l hl
    set K : ℝ := (5 + 2 * |τ|) * (M : ℝ) ^ 2 * Real.exp 4 * |(2 : ℝ) - 1 / 2|
    have hlim : Tendsto (fun T : ℝ => K * ((1 + |T|) * Real.exp (-T ^ 2))) l (𝓝 0) := by
      simpa using (H3Proof.tendsto_pg_abs l hl).const_mul K
    refine squeeze_zero_norm' (Eventually.of_forall fun T => ?_) hlim
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := (1 / 2 : ℝ)) (b := (2 : ℝ))
      (f := fun x : ℝ => F ((x : ℂ) + (T : ℂ) * Complex.I))
      (C := (5 + 2 * |τ|) * (M : ℝ) ^ 2 * Real.exp 4 * ((1 + |T|) * Real.exp (-T ^ 2)))
      (fun x hx => by
        rw [Set.uIoc_of_le (by norm_num)] at hx
        exact hF_strip x T hx.1.le hx.2)
    refine hbd.trans_eq ?_
    dsimp [K]; ring
  have hshift_F : ∫ v : ℝ, F ((2 : ℂ) + (v : ℂ) * Complex.I) =
      ∫ v : ℝ, F ((1 / 2 : ℂ) + (v : ℂ) * Complex.I) := by
    have h := shift_line_holomorphic F (1 / 2) 2 (by norm_num) hF_diff
      (by simpa using hF_line_int 2 (by norm_num) le_rfl)
      (by simpa using hF_line_int (1 / 2) le_rfl (by norm_num))
      (hF_horiz atTop tendsto_abs_atTop_atTop)
      (hF_horiz atBot tendsto_abs_atBot_atTop)
    simpa using h
  -- Split the integral on Re(w) = 2 into P + F, shift F to Re(w) = 1/2
  have hint_eq : ∫ v : ℝ, riemannZeta ((2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ)) *
        (M : ℂ) ^ ((2 : ℂ) + (v : ℂ) * Complex.I) *
        Complex.exp (((2 : ℂ) + (v : ℂ) * Complex.I) ^ 2) =
      (∫ v : ℝ, P v) + ∫ v : ℝ, F ((1 / 2 : ℂ) + (v : ℂ) * Complex.I) := by
    simp_rw [hsplit_fn]
    rw [integral_add hP_int (by simpa using hF_line_int 2 (by norm_num) le_rfl), hshift_F]
  rw [hint_eq, mul_add]
  -- Bound the Re(w) = 1/2 integral using Weyl subconvexity
  have hF_half_bd : ‖(1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ, F ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)‖ ≤
      (CW + 4) * 3 * Real.exp (1 / 4) * J *
        ((M : ℝ) ^ (1 / 2 : ℝ) * (|τ| + 2) ^ (1 / 6 : ℝ) * Real.log (|τ| + 2)) := by
    have hpref : ‖(1 / (2 * (Real.pi : ℂ)))‖ ≤ 1 := by
      rw [norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, div_le_one (by positivity)]
      linarith [Real.pi_gt_three]
    rw [norm_mul]
    have hpt_bd : ∀ v : ℝ,
        ‖F ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)‖ ≤
          ((CW + 4) * 3 * Real.exp (1 / 4) *
            ((M : ℝ) ^ (1 / 2 : ℝ) * (|τ| + 2) ^ (1 / 6 : ℝ) * Real.log (|τ| + 2))) *
          ((|v| + 2) ^ 2 * Real.exp (-v ^ 2)) := by
      intro v
      dsimp [F]
      rw [norm_mul, norm_mul, Complex.norm_natCast_cpow_of_pos hM, H3Proof.norm_cexp_sq]
      have hr : ((1 / 2 : ℂ) + (v : ℂ) * Complex.I).re = 1 / 2 := by simp
      have hi : ((1 / 2 : ℂ) + (v : ℂ) * Complex.I).im = v := by simp
      rw [hr, hi]
      have hs_eq : (1 / 2 : ℂ) + (v : ℂ) * Complex.I + Complex.I * (τ : ℂ) =
          1 / 2 + Complex.I * ((τ + v : ℝ) : ℂ) := by push_cast; ring
      rw [hs_eq]
      have hne1 : (1 / 2 : ℂ) + Complex.I * ((τ + v : ℝ) : ℂ) ≠ 1 := by
        intro h; have := congrArg Complex.re h; simp at this
      have hreg_eq : RiemannZeta.zetaReg (1 / 2 + Complex.I * ((τ + v : ℝ) : ℂ)) =
          riemannZeta (1 / 2 + Complex.I * ((τ + v : ℝ) : ℂ)) -
            1 / ((1 / 2 : ℂ) + Complex.I * ((τ + v : ℝ) : ℂ) - 1) := by
        have := RiemannZeta.riemannZeta_eq_inv_add_zetaReg (by simp) hne1
        linear_combination -this
      have hinv_le : ‖1 / ((1 / 2 : ℂ) + Complex.I * ((τ + v : ℝ) : ℂ) - 1)‖ ≤ 2 := by
        rw [norm_div, norm_one]
        have hge : (1 / 2 : ℝ) ≤ ‖(1 / 2 : ℂ) + Complex.I * ((τ + v : ℝ) : ℂ) - 1‖ := by
          have := Complex.abs_re_le_norm ((1 / 2 : ℂ) + Complex.I * ((τ + v : ℝ) : ℂ) - 1)
          have hr1 : ((1 / 2 : ℂ) + Complex.I * ((τ + v : ℝ) : ℂ) - 1).re = -(1 / 2) := by
            simp; norm_num
          rw [hr1, abs_neg, abs_of_pos (by norm_num)] at this; exact this
        rw [div_le_iff₀ (by linarith)]; linarith
      have hlog_ge : (1 / 2 : ℝ) ≤ Real.log (|τ + v| + 2) := by
        have h1 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
        exact h1.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg (τ + v)]))
      have hrpow_ge : (1 : ℝ) ≤ (|τ + v| + 2) ^ (1 / 6 : ℝ) :=
        Real.one_le_rpow (by linarith [abs_nonneg (τ + v)]) (by norm_num)
      have hzr : ‖RiemannZeta.zetaReg (1 / 2 + Complex.I * ((τ + v : ℝ) : ℂ))‖ ≤
          (CW + 4) * (|τ + v| + 2) ^ (1 / 6 : ℝ) * Real.log (|τ + v| + 2) := by
        rw [hreg_eq]
        have htri := norm_sub_le (riemannZeta (1 / 2 + Complex.I * ((τ + v : ℝ) : ℂ)))
          (1 / ((1 / 2 : ℂ) + Complex.I * ((τ + v : ℝ) : ℂ) - 1))
        have hw := hCW (τ + v)
        have h4 : (2 : ℝ) ≤ 4 * (|τ + v| + 2) ^ (1 / 6 : ℝ) * Real.log (|τ + v| + 2) := by nlinarith
        linarith
      -- Factor |τ + v| + 2 ≤ (|τ| + 2) * (|v| + 2)
      have hfac : |τ + v| + 2 ≤ (|τ| + 2) * (|v| + 2) := by
        have := abs_add_le τ v
        nlinarith [abs_nonneg τ, abs_nonneg v]
      have hrpow_fac : (|τ + v| + 2) ^ (1 / 6 : ℝ) ≤
          (|τ| + 2) ^ (1 / 6 : ℝ) * (|v| + 2) := by
        calc (|τ + v| + 2) ^ (1 / 6 : ℝ)
            ≤ ((|τ| + 2) * (|v| + 2)) ^ (1 / 6 : ℝ) :=
              Real.rpow_le_rpow (by positivity) hfac (by norm_num)
          _ = (|τ| + 2) ^ (1 / 6 : ℝ) * (|v| + 2) ^ (1 / 6 : ℝ) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ ≤ (|τ| + 2) ^ (1 / 6 : ℝ) * (|v| + 2) := by
              gcongr
              calc (|v| + 2) ^ (1 / 6 : ℝ) ≤ (|v| + 2) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg v]) (by norm_num)
                _ = |v| + 2 := Real.rpow_one _
      have hlog_fac : Real.log (|τ + v| + 2) ≤ 3 * Real.log (|τ| + 2) * (|v| + 2) := by
        have h1 : Real.log (|τ + v| + 2) ≤ Real.log (|τ| + 2) + Real.log (|v| + 2) := by
          calc Real.log (|τ + v| + 2) ≤ Real.log ((|τ| + 2) * (|v| + 2)) :=
                Real.log_le_log (by positivity) hfac
            _ = Real.log (|τ| + 2) + Real.log (|v| + 2) :=
                Real.log_mul (by positivity) (by positivity)
        have hlt_v : Real.log (|v| + 2) ≤ |v| + 2 := by
          linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < |v| + 2 by positivity)]
        have hlogτ : (1 / 2 : ℝ) ≤ Real.log (|τ| + 2) := by
          have : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
          exact this.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg τ]))
        nlinarith [abs_nonneg v]
      have hexp_eq : Real.exp ((1 / 2 : ℝ) ^ 2 - v ^ 2) = Real.exp (1 / 4) * Real.exp (-v ^ 2) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hexp_eq]
      have hprod_le : (|τ + v| + 2) ^ (1 / 6 : ℝ) * Real.log (|τ + v| + 2) ≤
          3 * ((|τ| + 2) ^ (1 / 6 : ℝ) * Real.log (|τ| + 2)) * (|v| + 2) ^ 2 := by
        have hnn1 : 0 ≤ (|τ + v| + 2) ^ (1 / 6 : ℝ) := by positivity
        have hnn2 : 0 ≤ Real.log (|τ + v| + 2) := by linarith
        have hmul := mul_le_mul hrpow_fac hlog_fac hnn2 (by positivity)
        linarith
      have hzr2 : ‖RiemannZeta.zetaReg (1 / 2 + Complex.I * ((τ + v : ℝ) : ℂ))‖ ≤
          (CW + 4) * (3 * ((|τ| + 2) ^ (1 / 6 : ℝ) * Real.log (|τ| + 2)) * (|v| + 2) ^ 2) := by
        calc ‖RiemannZeta.zetaReg (1 / 2 + Complex.I * ((τ + v : ℝ) : ℂ))‖
            ≤ (CW + 4) * ((|τ + v| + 2) ^ (1 / 6 : ℝ) * Real.log (|τ + v| + 2)) := by
              linarith
          _ ≤ (CW + 4) * (3 * ((|τ| + 2) ^ (1 / 6 : ℝ) * Real.log (|τ| + 2)) * (|v| + 2) ^ 2) :=
              mul_le_mul_of_nonneg_left hprod_le (by positivity)
      calc ‖RiemannZeta.zetaReg (1 / 2 + Complex.I * ((τ + v : ℝ) : ℂ))‖ *
            (M : ℝ) ^ (1 / 2 : ℝ) * (Real.exp (1 / 4) * Real.exp (-v ^ 2))
          ≤ ((CW + 4) * (3 * ((|τ| + 2) ^ (1 / 6 : ℝ) * Real.log (|τ| + 2)) * (|v| + 2) ^ 2)) *
              (M : ℝ) ^ (1 / 2 : ℝ) * (Real.exp (1 / 4) * Real.exp (-v ^ 2)) := by gcongr
        _ = _ := by ring
    have hint_bd : ‖∫ v : ℝ, F ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)‖ ≤
        (CW + 4) * 3 * Real.exp (1 / 4) * J *
          ((M : ℝ) ^ (1 / 2 : ℝ) * (|τ| + 2) ^ (1 / 6 : ℝ) * Real.log (|τ| + 2)) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hdom_int := hv_int.const_mul
        ((CW + 4) * 3 * Real.exp (1 / 4) *
          ((M : ℝ) ^ (1 / 2 : ℝ) * (|τ| + 2) ^ (1 / 6 : ℝ) * Real.log (|τ| + 2)))
      have hmono := integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        hdom_int (Eventually.of_forall hpt_bd)
      rw [integral_const_mul] at hmono
      linarith
    have hnn : 0 ≤ ‖∫ v : ℝ, F ((1 / 2 : ℂ) + (v : ℂ) * Complex.I)‖ := norm_nonneg _
    nlinarith
  have hP_bd := norm_pole_integral_le hM τ
  have h1_le : (1 : ℝ) ≤ 2 * ((M : ℝ) ^ (1 / 2 : ℝ) * (|τ| + 2) ^ (1 / 6 : ℝ) * Real.log (|τ| + 2)) := by
    have h1 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow (by exact_mod_cast hM) (by norm_num)
    have h2 : (1 : ℝ) ≤ (|τ| + 2) ^ (1 / 6 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg τ]) (by norm_num)
    have h3 : (1 / 2 : ℝ) ≤ Real.log (|τ| + 2) := by
      have : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
      exact this.trans (Real.log_le_log (by norm_num) (by linarith [abs_nonneg τ]))
    have h12 : (1 : ℝ) ≤ (M : ℝ) ^ (1 / 2 : ℝ) * (|τ| + 2) ^ (1 / 6 : ℝ) := by nlinarith
    nlinarith
  have hC1 : Real.exp 1 ≤ C := le_trans (by linarith) (le_max_left _ _)
  have hC2 : 2 + (CW + 4) * 3 * Real.exp (1 / 4) * J ≤ C :=
    le_trans (by linarith) (le_max_right _ _)
  have htri := norm_add_le ((1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ, P v)
    ((1 / (2 * (Real.pi : ℂ))) * ∫ v : ℝ, F ((1 / 2 : ℂ) + (v : ℂ) * Complex.I))
  have hposA : 0 ≤ (M : ℝ) * Real.exp (-τ ^ 2) := by positivity
  have hposB : 0 ≤ (M : ℝ) ^ (1 / 2 : ℝ) * (|τ| + 2) ^ (1 / 6 : ℝ) * Real.log (|τ| + 2) :=
    mul_nonneg (by positivity) (Real.log_nonneg (by linarith [abs_nonneg τ]))
  nlinarith

/- ### 5. Halasz Duality + T0 Subdivision -> Large Values Bound -/

lemma sum_exp_neg_sq_separated (W : Finset ℝ)
    (hsep : ∀ t1 ∈ W, ∀ t2 ∈ W, t1 ≠ t2 → 1 ≤ |t1 - t2|) (t1 : ℝ) :
    ∑ t2 ∈ W, Real.exp (-(t1 - t2) ^ 2) ≤ 4 := by
  -- Map each t2 ∈ W to k = ⌊|t1 - t2|⌋₊; at most 2 elements per k
  by_cases hne : W.Nonempty
  · set K : ℕ := (W.image (fun t2 => ⌊|t1 - t2|⌋₊)).max' (hne.image _) + 1
    have hpart : ∑ t2 ∈ W, Real.exp (-(t1 - t2) ^ 2) =
        ∑ k ∈ Finset.range K,
          ∑ t2 ∈ W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k), Real.exp (-(t1 - t2) ^ 2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := W) (t := Finset.range K)
        (g := fun t2 => ⌊|t1 - t2|⌋₊)]
      intro t2 ht2
      rw [Finset.mem_range]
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
        by_contra hab
        simp only [Fp, F, Finset.mem_filter] at ha hb
        have hsep_ab := hsep a ha.1.1 b hb.1.1 hab
        have hka1 : (k : ℝ) ≤ |t1 - a| := by rw [← ha.1.2]; exact Nat.floor_le (abs_nonneg _)
        have hka2 : |t1 - a| < (k : ℝ) + 1 := by rw [← ha.1.2]; exact Nat.lt_floor_add_one _
        have hkb1 : (k : ℝ) ≤ |t1 - b| := by rw [← hb.1.2]; exact Nat.floor_le (abs_nonneg _)
        have hkb2 : |t1 - b| < (k : ℝ) + 1 := by rw [← hb.1.2]; exact Nat.lt_floor_add_one _
        rw [abs_of_nonpos (by linarith)] at hka1 hka2 hkb1 hkb2
        have : |a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
        linarith
      have hm1 : Fm.card ≤ 1 := Finset.card_le_one.mpr fun a ha b hb => by
        by_contra hab
        simp only [Fm, F, Finset.mem_filter] at ha hb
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
        ∑ t2 ∈ W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k), Real.exp (-(t1 - t2) ^ 2) ≤
          2 * (Real.exp (-1)) ^ k := by
      intro k _
      have hterm : ∀ t2 ∈ W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k),
          Real.exp (-(t1 - t2) ^ 2) ≤ (Real.exp (-1)) ^ k := by
        intro t2 ht2
        have hk : ⌊|t1 - t2|⌋₊ = k := (Finset.mem_filter.mp ht2).2
        have hkle : (k : ℝ) ≤ |t1 - t2| := by rw [← hk]; exact Nat.floor_le (abs_nonneg _)
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        have hk_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          have : k ≤ k * k := Nat.le_mul_self k
          exact_mod_cast (by simpa [sq] using this : k ≤ k ^ 2)
        have hsq : (k : ℝ) ^ 2 ≤ (t1 - t2) ^ 2 := by
          rw [← sq_abs (t1 - t2)]
          exact pow_le_pow_left₀ (Nat.cast_nonneg k) hkle 2
        linarith
      calc ∑ t2 ∈ W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k), Real.exp (-(t1 - t2) ^ 2)
          ≤ ∑ _t2 ∈ W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k), (Real.exp (-1)) ^ k :=
            Finset.sum_le_sum hterm
        _ = ((W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k)).card : ℝ) * (Real.exp (-1)) ^ k := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 2 * (Real.exp (-1)) ^ k := by
            gcongr; exact_mod_cast hfiber_card k
    calc ∑ k ∈ Finset.range K,
            ∑ t2 ∈ W.filter (fun t2 => ⌊|t1 - t2|⌋₊ = k), Real.exp (-(t1 - t2) ^ 2)
        ≤ ∑ k ∈ Finset.range K, 2 * (Real.exp (-1)) ^ k := Finset.sum_le_sum hfiber_sum
      _ = 2 * ∑ k ∈ Finset.range K, (Real.exp (-1)) ^ k := by rw [Finset.mul_sum]
      _ ≤ 2 * (1 / (1 - Real.exp (-1))) := by
          gcongr
          have hr_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
          have hr_nn : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
          rw [geom_sum_eq hr_lt.ne]
          have hnum : (Real.exp (-1)) ^ K - 1 ≥ -1 := by linarith [pow_nonneg hr_nn K]
          have h1 : ((Real.exp (-1)) ^ K - 1) / (Real.exp (-1) - 1) =
              (1 - (Real.exp (-1)) ^ K) / (1 - Real.exp (-1)) := by
            field_simp [sub_ne_zero.mpr hr_lt.ne, sub_ne_zero.mpr hr_lt.ne']; ring
          rw [h1]
          exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn K]) (by linarith)
      _ ≤ 4 := by
          have he : Real.exp (-1) ≤ 1 / 2 := by
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
            linarith [Real.add_one_le_exp (1 : ℝ)]
          have h1 : 1 / (1 - Real.exp (-1)) ≤ 2 := by
            rw [div_le_iff₀ (by linarith)]; linarith
          linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    rw [hne, Finset.sum_empty]; norm_num

lemma halasz_duality_interval {C_H : ℝ} (hCH_pos : 0 < C_H)
    (hCH : ∀ (M : ℕ) (τ : ℝ), 1 ≤ M →
      ‖HKernel M τ‖ ≤
        C_H * ((M : ℝ) * Real.exp (-τ ^ 2) +
          (M : ℝ) ^ (1 / 2 : ℝ) * (|τ| + 2) ^ (1 / 6 : ℝ) * Real.log (|τ| + 2)))
    {M : ℕ} (hM : 1 ≤ M) (a : ℕ → ℂ) {T1 T0 V : ℝ} (hT0 : 0 ≤ T0) (hV : 0 < V)
    (W0 : Finset ℝ) (hW0_rng : ∀ t ∈ W0, T1 ≤ t ∧ t ≤ T1 + T0)
    (hW0_sep : ∀ t1 ∈ W0, ∀ t2 ∈ W0, t1 ≠ t2 → 1 ≤ |t1 - t2|)
    (hW0_val : ∀ t ∈ W0, V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖) :
    let G := ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2
    ((W0.card : ℝ) * V) ^ 2 ≤
      24 * C_H * G * (M : ℝ) * (W0.card : ℝ) +
        6 * C_H * G * (M : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2) ^ (1 / 6 : ℝ) * Real.log (T0 + 2) *
          (W0.card : ℝ) ^ 2 := by
  intro G
  set D : ℝ → ℂ := fun t => ∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))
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
  -- Step 1: W0.card * V ≤ ∑_n ‖a n‖ * ‖∑_t c t * n^(-I*t)‖
  have hstep1 : (W0.card : ℝ) * V ≤
      ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ := by
    calc (W0.card : ℝ) * V
        = ∑ _t ∈ W0, V := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ t ∈ W0, ‖D t‖ := Finset.sum_le_sum fun t ht => hW0_val t ht
      _ = (∑ t ∈ W0, c t * D t).re := by rw [Complex.re_sum]; exact Finset.sum_congr rfl fun t _ => (hc_mul t).symm
      _ = (∑ n ∈ Finset.Ioc M (2 * M), a n * ∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))).re := by
          congr 1
          dsimp [D]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun n _ => ?_
          refine Finset.sum_congr rfl fun t _ => by ring
      _ ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * ∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ :=
          Complex.re_le_norm _
      _ ≤ ∑ n ∈ Finset.Ioc M (2 * M), ‖a n * ∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ :=
          norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun n _ => norm_mul _ _
  -- Step 2: Cauchy-Schwarz + Gaussian smoothing (1 ≤ 6 * wGauss M n on Ioc M (2*M))
  have hCS : ((W0.card : ℝ) * V) ^ 2 ≤
      G * ∑ n ∈ Finset.Ioc M (2 * M), ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 := by
    have hsq := sq_le_sq' (by linarith [mul_nonneg (Nat.cast_nonneg W0.card) hV.le]) hstep1
    exact hsq.trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  -- Summability of weighted norm^2 over all n : ℕ
  have hterm_eq : ∀ n : ℕ,
      wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 =
      (∑ t1 ∈ W0, ∑ t2 ∈ W0,
        (c t1 * starRingEnd ℂ (c t2)) *
          (((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * ((t1 - t2 : ℝ) : ℂ))))).re := by
    intro n
    have hns : ((‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 : ℝ) : ℂ) =
        (∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) *
          starRingEnd ℂ (∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hre := congrArg Complex.re hns
    rw [Complex.ofReal_re] at hre
    have hre2 : wGauss M n *
        ((∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) *
          starRingEnd ℂ (∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ))))).re =
        (((wGauss M n : ℝ) : ℂ) *
          ((∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))) *
            starRingEnd ℂ (∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))))).re := by
      simp [Complex.mul_re]
    rw [hre, hre2]
    congr 1
    rw [map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [wGauss]
    · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      have hconj_pow : starRingEnd ℂ ((n : ℂ) ^ (-(Complex.I * (t2 : ℂ)))) =
          (n : ℂ) ^ (Complex.I * (t2 : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero hn_ne, Complex.cpow_def_of_ne_zero hn_ne]
        have hlog : Complex.log (n : ℂ) = ((Real.log (n : ℝ) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_natCast, Complex.ofReal_log hn_pos.le]
        rw [hlog, ← Complex.exp_conj]
        congr 1
        rw [map_mul, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
        ring
      have hprod_pow : (n : ℂ) ^ (-(Complex.I * (t1 : ℂ))) * (n : ℂ) ^ (Complex.I * (t2 : ℂ)) =
          (n : ℂ) ^ (-(Complex.I * ((t1 - t2 : ℝ) : ℂ))) := by
        rw [← Complex.cpow_add _ _ hn_ne]
        congr 1; push_cast; ring
      rw [map_mul, hconj_pow]
      calc ((wGauss M n : ℝ) : ℂ) *
            ((c t1 * (n : ℂ) ^ (-(Complex.I * (t1 : ℂ)))) *
              (starRingEnd ℂ (c t2) * (n : ℂ) ^ (Complex.I * (t2 : ℂ))))
          = (c t1 * starRingEnd ℂ (c t2)) * (((wGauss M n : ℝ) : ℂ) *
              ((n : ℂ) ^ (-(Complex.I * (t1 : ℂ))) * (n : ℂ) ^ (Complex.I * (t2 : ℂ)))) := by ring
        _ = _ := by rw [hprod_pow]
  have hsumm_pair : ∀ t1 t2 : ℝ,
      Summable (fun n : ℕ =>
        (c t1 * starRingEnd ℂ (c t2)) *
          (((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * ((t1 - t2 : ℝ) : ℂ))))) :=
    fun t1 t2 => (summable_wGauss_mul M hM (t1 - t2)).mul_left _
  have hsumm_w : Summable (fun n : ℕ =>
      wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2) := by
    simp_rw [hterm_eq]
    have hsumC : Summable (fun n : ℕ => ∑ t1 ∈ W0, ∑ t2 ∈ W0,
        (c t1 * starRingEnd ℂ (c t2)) *
          (((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * ((t1 - t2 : ℝ) : ℂ))))) :=
      summable_sum fun t1 _ => summable_sum fun t2 _ => hsumm_pair t1 t2
    exact Complex.reCLM.summable hsumC
  have hsmooth : ∑ n ∈ Finset.Ioc M (2 * M),
      ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 ≤
      6 * ∑' n : ℕ, wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 := by
    calc ∑ n ∈ Finset.Ioc M (2 * M), ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2
        ≤ ∑ n ∈ Finset.Ioc M (2 * M),
            6 * (wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hw := wGauss_ge_inv_six hM hn
          nlinarith [sq_nonneg ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖]
      _ = 6 * ∑ n ∈ Finset.Ioc M (2 * M),
            wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 := by
          rw [Finset.mul_sum]
      _ ≤ 6 * ∑' n : ℕ, wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 := by
          gcongr
          exact Summable.sum_le_tsum (Finset.Ioc M (2 * M))
            (fun n _ => mul_nonneg (wGauss_nonneg M n) (sq_nonneg _)) hsumm_w
  -- Swap tsum with double sum over W0 × W0
  have htsum_eq : ∑' n : ℕ, wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 =
      (∑ t1 ∈ W0, ∑ t2 ∈ W0, (c t1 * starRingEnd ℂ (c t2)) * HKernel M (t1 - t2)).re := by
    simp_rw [hterm_eq]
    have hsumC : Summable (fun n : ℕ => ∑ t1 ∈ W0, ∑ t2 ∈ W0,
        (c t1 * starRingEnd ℂ (c t2)) *
          (((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * ((t1 - t2 : ℝ) : ℂ))))) :=
      summable_sum fun t1 _ => summable_sum fun t2 _ => hsumm_pair t1 t2
    have hre_tsum : (∑' n : ℕ, (∑ t1 ∈ W0, ∑ t2 ∈ W0,
        (c t1 * starRingEnd ℂ (c t2)) *
          (((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * ((t1 - t2 : ℝ) : ℂ))))).re) =
        (∑' n : ℕ, ∑ t1 ∈ W0, ∑ t2 ∈ W0,
          (c t1 * starRingEnd ℂ (c t2)) *
            (((wGauss M n : ℝ) : ℂ) * (n : ℂ) ^ (-(Complex.I * ((t1 - t2 : ℝ) : ℂ))))).re :=
      (Complex.reCLM.map_tsum hsumC).symm
    rw [hre_tsum]
    congr 1
    rw [Summable.tsum_finsetSum (fun t1 _ => summable_sum fun t2 _ => hsumm_pair t1 t2)]
    refine Finset.sum_congr rfl fun t1 _ => ?_
    rw [Summable.tsum_finsetSum (fun t2 _ => hsumm_pair t1 t2)]
    refine Finset.sum_congr rfl fun t2 _ => ?_
    rw [tsum_mul_left]
    rfl
  -- Bound double sum of HKernel M (t1 - t2)
  have hdouble_bd : ∑' n : ℕ, wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2 ≤
      4 * C_H * (M : ℝ) * (W0.card : ℝ) +
        C_H * (M : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2) ^ (1 / 6 : ℝ) * Real.log (T0 + 2) * (W0.card : ℝ) ^ 2 := by
    rw [htsum_eq]
    refine (Complex.re_le_norm _).trans ?_
    calc ‖∑ t1 ∈ W0, ∑ t2 ∈ W0, (c t1 * starRingEnd ℂ (c t2)) * HKernel M (t1 - t2)‖
        ≤ ∑ t1 ∈ W0, ∑ t2 ∈ W0, ‖(c t1 * starRingEnd ℂ (c t2)) * HKernel M (t1 - t2)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun t1 _ => norm_sum_le _ _)
      _ = ∑ t1 ∈ W0, ∑ t2 ∈ W0, ‖HKernel M (t1 - t2)‖ := by
          refine Finset.sum_congr rfl fun t1 _ => Finset.sum_congr rfl fun t2 _ => ?_
          rw [norm_mul, norm_mul, hc_norm, Complex.norm_conj, hc_norm, mul_one, one_mul]
      _ ≤ ∑ t1 ∈ W0, ∑ t2 ∈ W0,
            C_H * ((M : ℝ) * Real.exp (-(t1 - t2) ^ 2) +
              (M : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2) ^ (1 / 6 : ℝ) * Real.log (T0 + 2)) := by
          refine Finset.sum_le_sum fun t1 ht1 => Finset.sum_le_sum fun t2 ht2 => ?_
          refine (hCH M (t1 - t2) hM).trans ?_
          have hdiff : |t1 - t2| ≤ T0 := abs_le.mpr
            ⟨by linarith [(hW0_rng t1 ht1).1, (hW0_rng t2 ht2).2],
             by linarith [(hW0_rng t1 ht1).2, (hW0_rng t2 ht2).1]⟩
          have h1 : (|t1 - t2| + 2) ^ (1 / 6 : ℝ) ≤ (T0 + 2) ^ (1 / 6 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
          have h2 : Real.log (|t1 - t2| + 2) ≤ Real.log (T0 + 2) :=
            Real.log_le_log (by positivity) (by linarith)
          have hlog_nn : 0 ≤ Real.log (|t1 - t2| + 2) :=
            Real.log_nonneg (by linarith [abs_nonneg (t1 - t2)])
          have hmul : (|t1 - t2| + 2) ^ (1 / 6 : ℝ) * Real.log (|t1 - t2| + 2) ≤
              (T0 + 2) ^ (1 / 6 : ℝ) * Real.log (T0 + 2) :=
            mul_le_mul h1 h2 hlog_nn (by positivity)
          have hM12_nn : 0 ≤ (M : ℝ) ^ (1 / 2 : ℝ) := by positivity
          have hprod : (M : ℝ) ^ (1 / 2 : ℝ) * (|t1 - t2| + 2) ^ (1 / 6 : ℝ) * Real.log (|t1 - t2| + 2) ≤
              (M : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2) ^ (1 / 6 : ℝ) * Real.log (T0 + 2) := by
            calc _ = (M : ℝ) ^ (1 / 2 : ℝ) * ((|t1 - t2| + 2) ^ (1 / 6 : ℝ) * Real.log (|t1 - t2| + 2)) := by ring
              _ ≤ (M : ℝ) ^ (1 / 2 : ℝ) * ((T0 + 2) ^ (1 / 6 : ℝ) * Real.log (T0 + 2)) :=
                  mul_le_mul_of_nonneg_left hmul hM12_nn
              _ = _ := by ring
          nlinarith
      _ = C_H * (M : ℝ) * (∑ t1 ∈ W0, ∑ t2 ∈ W0, Real.exp (-(t1 - t2) ^ 2)) +
            C_H * (M : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2) ^ (1 / 6 : ℝ) * Real.log (T0 + 2) *
              (W0.card : ℝ) ^ 2 := by
          have hexp : ∀ t1 t2 : ℝ,
              C_H * ((M : ℝ) * Real.exp (-(t1 - t2) ^ 2) +
                (M : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2) ^ (1 / 6 : ℝ) * Real.log (T0 + 2)) =
              C_H * (M : ℝ) * Real.exp (-(t1 - t2) ^ 2) +
                C_H * (M : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2) ^ (1 / 6 : ℝ) * Real.log (T0 + 2) := by
            intro t1 t2; ring
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ 4 * C_H * (M : ℝ) * (W0.card : ℝ) +
            C_H * (M : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2) ^ (1 / 6 : ℝ) * Real.log (T0 + 2) *
              (W0.card : ℝ) ^ 2 := by
          have hsum4 : ∑ t1 ∈ W0, ∑ t2 ∈ W0, Real.exp (-(t1 - t2) ^ 2) ≤ 4 * (W0.card : ℝ) := by
            calc ∑ t1 ∈ W0, ∑ t2 ∈ W0, Real.exp (-(t1 - t2) ^ 2)
                ≤ ∑ _t1 ∈ W0, (4 : ℝ) := Finset.sum_le_sum fun t1 _ => sum_exp_neg_sq_separated W0 hW0_sep t1
              _ = 4 * (W0.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
          have hmul4 : C_H * (M : ℝ) * (∑ t1 ∈ W0, ∑ t2 ∈ W0, Real.exp (-(t1 - t2) ^ 2)) ≤
              4 * C_H * (M : ℝ) * (W0.card : ℝ) := by
            calc C_H * (M : ℝ) * (∑ t1 ∈ W0, ∑ t2 ∈ W0, Real.exp (-(t1 - t2) ^ 2))
                ≤ C_H * (M : ℝ) * (4 * (W0.card : ℝ)) :=
                  mul_le_mul_of_nonneg_left hsum4 (by positivity)
              _ = 4 * C_H * (M : ℝ) * (W0.card : ℝ) := by ring
          linarith
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ((W0.card : ℝ) * V) ^ 2
      ≤ G * (6 * ∑' n : ℕ, wGauss M n * ‖∑ t ∈ W0, c t * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖ ^ 2) :=
        hCS.trans (mul_le_mul_of_nonneg_left hsmooth hG_nn)
    _ ≤ G * (6 * (4 * C_H * (M : ℝ) * (W0.card : ℝ) +
          C_H * (M : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2) ^ (1 / 6 : ℝ) * Real.log (T0 + 2) *
            (W0.card : ℝ) ^ 2)) :=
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
    have ha_lo := Nat.floor_le ha0
    have ha_hi := Nat.lt_floor_add_one (a - T1)
    have hb_lo := Nat.floor_le hb0
    have hb_hi := Nat.lt_floor_add_one (b - T1)
    rw [heq] at ha_lo ha_hi
    have : |a - b| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    linarith
  have hmaps : ∀ a ∈ W, ⌊a - T1⌋₊ ∈ Finset.range K := by
    intro a ha
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Nat.floor_mono (by linarith [(hrng a ha).2]))
  have hcard : W.card ≤ K := by
    calc W.card = (W.image (fun a => ⌊a - T1⌋₊)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range K).card := Finset.card_le_card (Finset.image_subset_iff.mpr hmaps)
      _ = K := Finset.card_range K
  have hKR : (K : ℝ) ≤ T0 + 1 := by
    dsimp [K]; push_cast; linarith [Nat.floor_le hT0]
  exact (by exact_mod_cast hcard : (W.card : ℝ) ≤ (K : ℝ)).trans hKR

theorem halasz_weyl_large_values :
    ∃ C : ℝ, 0 < C ∧ ∀ (M : ℕ) (a : ℕ → ℂ) (T V : ℝ) (W : Finset ℝ),
      1 ≤ M → 2 ≤ T → 0 < V →
      (∀ t ∈ W, T ≤ t ∧ t ≤ 2 * T) →
      (∀ t1 ∈ W, ∀ t2 ∈ W, t1 ≠ t2 → 1 ≤ |t1 - t2|) →
      (∀ t ∈ W, V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖) →
      let G := ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2
      (W.card : ℝ) ≤
        C * (G * (M : ℝ) / V ^ 2 +
          T * (Real.log (T + 2)) ^ 6 * (G ^ 7 * (M : ℝ) ^ 4 / V ^ 14)) := by
  obtain ⟨C_H, hCH_pos, hCH⟩ := HKernel_weyl_bound
  set A : ℝ := 6 * C_H
  have hA_pos : 0 < A := by dsimp [A]; positivity
  set C : ℝ := max (8 * A) (24 * A * (2 * A) ^ 6 + 6 * (2 * A) ^ 6)
  refine ⟨C, by positivity, fun M a T V W hM hT hV hW_rng hW_sep hW_val => ?_⟩
  intro G
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hG_nn : 0 ≤ G := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hL_pos : 0 < Real.log (T + 2) := Real.log_pos (by linarith)
  -- Empty W is trivial
  by_cases hW_emp : W = ∅
  · rw [hW_emp, Finset.card_empty, Nat.cast_zero]; positivity
  have hW_ne : W.Nonempty := Finset.nonempty_iff_ne_empty.mpr hW_emp
  -- Cauchy-Schwarz on D(t) for any t ∈ W gives V^2 ≤ G * M (and hence 0 < G)
  have hV2_le_GM : V ^ 2 ≤ G * (M : ℝ) := by
    obtain ⟨t0, ht0⟩ := hW_ne
    have h1 := hW_val t0 ht0
    have htri : ‖∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(Complex.I * (t0 : ℂ)))‖ ≤
        ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ := by
      refine (norm_sum_le _ _).trans_eq ?_
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos : 0 < n := by simp only [Finset.mem_Ioc] at hn; omega
      rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn_pos]
      have hre : (-(Complex.I * (t0 : ℂ))).re = 0 := by simp
      rw [hre, Real.rpow_zero, mul_one]
    have hsq := sq_le_sq' (by linarith) (h1.trans htri)
    have hcs := sq_sum_le_card_mul_sum_sq (s := Finset.Ioc M (2 * M)) (f := fun n => ‖a n‖)
    rw [Nat.card_Ioc, show 2 * M - M = M by omega] at hcs
    linarith
  have hG_pos : 0 < G := by
    by_contra hle
    push Not at hle
    have hG0 : G = 0 := le_antisymm hle hG_nn
    rw [hG0, zero_mul] at hV2_le_GM
    nlinarith [sq_pos_of_pos hV]
  -- Helper: on any subinterval of length T0 ≤ T satisfying A * G * M^(1/2) * (T0 + 2)^(1/6) * L ≤ V^2 / 2,
  -- we have W0.card ≤ 8 * A * G * M / V^2
  set L : ℝ := Real.log (T + 2)
  have hsub_bd : ∀ (T1 T0 : ℝ) (W0 : Finset ℝ), 0 ≤ T0 → T0 ≤ T →
      (∀ t ∈ W0, T1 ≤ t ∧ t ≤ T1 + T0) →
      (∀ t1 ∈ W0, ∀ t2 ∈ W0, t1 ≠ t2 → 1 ≤ |t1 - t2|) →
      (∀ t ∈ W0, V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖) →
      A * G * (M : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2) ^ (1 / 6 : ℝ) * L ≤ V ^ 2 / 2 →
      (W0.card : ℝ) ≤ 8 * A * G * (M : ℝ) / V ^ 2 := by
    intro T1 T0 W0 hT0 hT0_le hrng hsep hval hcond
    have hd := halasz_duality_interval hCH_pos hCH hM a hT0 hV W0 hrng hsep hval
    have hlog_le : Real.log (T0 + 2) ≤ L := Real.log_le_log (by linarith) (by linarith)
    have hquad_le : 6 * C_H * G * (M : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2) ^ (1 / 6 : ℝ) * Real.log (T0 + 2) ≤
        V ^ 2 / 2 := by
      calc 6 * C_H * G * (M : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2) ^ (1 / 6 : ℝ) * Real.log (T0 + 2)
          ≤ A * G * (M : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2) ^ (1 / 6 : ℝ) * L := by
            dsimp [A]; gcongr
        _ ≤ V ^ 2 / 2 := hcond
    have hW2 : (V ^ 2 / 2) * (W0.card : ℝ) ^ 2 ≤ 4 * A * G * (M : ℝ) * (W0.card : ℝ) := by
      have h1 : (6 * C_H * G * (M : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2) ^ (1 / 6 : ℝ) * Real.log (T0 + 2)) *
          (W0.card : ℝ) ^ 2 ≤ (V ^ 2 / 2) * (W0.card : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hquad_le (sq_nonneg _)
      have h2 : 24 * C_H * G * (M : ℝ) * (W0.card : ℝ) = 4 * A * G * (M : ℝ) * (W0.card : ℝ) := by
        dsimp [A]; ring
      nlinarith
    by_cases h0 : W0.card = 0
    · rw [h0, Nat.cast_zero]; positivity
    · have hpos : (0 : ℝ) < (W0.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      rw [le_div_iff₀ (sq_pos_of_pos hV)]
      nlinarith
  set B0 : ℝ := (V ^ 2 / (2 * A * G * (M : ℝ) ^ (1 / 2 : ℝ) * L)) ^ 6
  have hB0_pos : 0 < B0 := by dsimp [B0]; positivity
  have hB0_rpow : B0 ^ (1 / 6 : ℝ) = V ^ 2 / (2 * A * G * (M : ℝ) ^ (1 / 2 : ℝ) * L) := by
    dsimp [B0]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hinvB0 : 1 / B0 = (2 * A) ^ 6 * L ^ 6 * (G ^ 6 * (M : ℝ) ^ 3 / V ^ 12) := by
    dsimp [B0]
    have hM3 : ((M : ℝ) ^ (1 / 2 : ℝ)) ^ 6 = (M : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]; norm_num
    rw [div_pow, one_div_div, mul_pow, mul_pow, mul_pow, hM3, ← pow_mul]
    ring
  -- Case 1: B0 ≥ T + 2 (single interval [T, 2T])
  by_cases hcase1 : T + 2 ≤ B0
  · have hcond : A * G * (M : ℝ) ^ (1 / 2 : ℝ) * (T + 2) ^ (1 / 6 : ℝ) * L ≤ V ^ 2 / 2 := by
      have hr : (T + 2) ^ (1 / 6 : ℝ) ≤ B0 ^ (1 / 6 : ℝ) :=
        Real.rpow_le_rpow (by linarith) hcase1 (by norm_num)
      rw [hB0_rpow] at hr
      calc A * G * (M : ℝ) ^ (1 / 2 : ℝ) * (T + 2) ^ (1 / 6 : ℝ) * L
          ≤ A * G * (M : ℝ) ^ (1 / 2 : ℝ) * (V ^ 2 / (2 * A * G * (M : ℝ) ^ (1 / 2 : ℝ) * L)) * L := by
            gcongr
        _ = V ^ 2 / 2 := by field_simp [hA_pos.ne', hG_pos.ne', (Real.rpow_pos_of_pos hM_pos _).ne', hL_pos.ne']
    have hbd := hsub_bd T T W (by linarith) le_rfl (fun t ht => by
      have := hW_rng t ht; exact ⟨this.1, by linarith [this.2]⟩) hW_sep hW_val hcond
    have hC1 : 8 * A ≤ C := le_max_left _ _
    have hnn1 : 0 ≤ G * (M : ℝ) / V ^ 2 := by positivity
    have hnn2 : 0 ≤ T * L ^ 6 * (G ^ 7 * (M : ℝ) ^ 4 / V ^ 14) := by positivity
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
      intro t ht
      rw [Finset.mem_biUnion]
      set j : ℕ := ⌊(t - T) / T0⌋₊
      have ht_lo : 0 ≤ (t - T) / T0 := div_nonneg (by linarith [(hW_rng t ht).1]) (by linarith)
      have hj_lt : j < K := by
        dsimp [j, K]
        exact Nat.lt_succ_of_le (Nat.floor_mono
          (div_le_div_of_nonneg_right (by linarith [(hW_rng t ht).2]) (by linarith)))
      refine ⟨j, Finset.mem_range.mpr hj_lt, Finset.mem_filter.mpr ⟨ht, ?_, ?_⟩⟩
      · have := (le_div_iff₀ (by linarith : 0 < T0)).mp (Nat.floor_le ht_lo)
        linarith
      · have := (div_lt_iff₀ (by linarith : 0 < T0)).mp (Nat.lt_floor_add_one ((t - T) / T0))
        push_cast; linarith
    have hcond : A * G * (M : ℝ) ^ (1 / 2 : ℝ) * (T0 + 2) ^ (1 / 6 : ℝ) * L ≤ V ^ 2 / 2 := by
      have hT02 : T0 + 2 = B0 := by dsimp [T0]; ring
      rw [hT02, hB0_rpow]
      have heq : A * G * (M : ℝ) ^ (1 / 2 : ℝ) * (V ^ 2 / (2 * A * G * (M : ℝ) ^ (1 / 2 : ℝ) * L)) * L =
          V ^ 2 / 2 := by
        field_simp [hA_pos.ne', hG_pos.ne', (Real.rpow_pos_of_pos hM_pos _).ne', hL_pos.ne']
      exact le_of_eq heq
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
      dsimp [K]
      push_cast
      have hfl : (⌊T / T0⌋₊ : ℝ) ≤ T / T0 := Nat.floor_le (by positivity)
      have hT0_ge : B0 / 3 ≤ T0 := by dsimp [T0]; linarith
      have hdiv : T / T0 ≤ 3 * T / B0 := by
        calc T / T0 ≤ T / (B0 / 3) := div_le_div_of_nonneg_left (by linarith) (by positivity) hT0_ge
          _ = 3 * T / B0 := by ring
      linarith
    have hprod_le : (1 + 3 * T / B0) * (8 * A * G * (M : ℝ) / V ^ 2) =
        8 * A * (G * (M : ℝ) / V ^ 2) +
          24 * A * (2 * A) ^ 6 * (T * L ^ 6 * (G ^ 7 * (M : ℝ) ^ 4 / V ^ 14)) := by
      have h1 : 3 * T / B0 = 3 * T * (1 / B0) := by ring
      rw [h1, hinvB0]
      ring
    have hC1 : 8 * A ≤ C := le_max_left _ _
    have hC2 : 24 * A * (2 * A) ^ 6 ≤ C :=
      (le_add_of_nonneg_right (by positivity)).trans (le_max_right _ _)
    have hstep := hcard_le.trans (mul_le_mul_of_nonneg_right hK_le (by positivity))
    rw [hprod_le] at hstep
    have hnn1 : 0 ≤ G * (M : ℝ) / V ^ 2 := by positivity
    have hnn2 : 0 ≤ T * L ^ 6 * (G ^ 7 * (M : ℝ) ^ 4 / V ^ 14) := by positivity
    nlinarith
  push Not at hcase2
  -- Case 3: B0 < 3 (trivial 1-separated bound W.card ≤ 2 * T, using 1 ≤ GM/V^2 and 1/3 < 1/B0)
  have hcard_triv : (W.card : ℝ) ≤ 2 * T := by
    have h := separated_card_le (T1 := T) (T0 := T) (by linarith) W
      (fun t ht => by have := hW_rng t ht; exact ⟨this.1, by linarith [this.2]⟩) hW_sep
    linarith
  have h1_le_ratio : (1 : ℝ) ≤ G * (M : ℝ) / V ^ 2 := (one_le_div (sq_pos_of_pos hV)).mpr hV2_le_GM
  have h13_lt : (1 / 3 : ℝ) ≤ 1 / B0 := by
    rw [one_div_le_one_div (by norm_num) hB0_pos]; linarith
  have hmul : (1 / 3 : ℝ) ≤ (2 * A) ^ 6 * L ^ 6 * (G ^ 7 * (M : ℝ) ^ 4 / V ^ 14) := by
    calc (1 / 3 : ℝ) = (1 : ℝ) * (1 / 3) := by ring
      _ ≤ (G * (M : ℝ) / V ^ 2) * (1 / B0) := mul_le_mul h1_le_ratio h13_lt (by norm_num) (by positivity)
      _ = (2 * A) ^ 6 * L ^ 6 * (G ^ 7 * (M : ℝ) ^ 4 / V ^ 14) := by rw [hinvB0]; ring
  have h2T : 2 * T ≤ 6 * (2 * A) ^ 6 * (T * L ^ 6 * (G ^ 7 * (M : ℝ) ^ 4 / V ^ 14)) := by
    have := mul_le_mul_of_nonneg_left hmul (show (0 : ℝ) ≤ 6 * T by linarith)
    linarith
  have hC2 : 6 * (2 * A) ^ 6 ≤ C := le_trans (by linarith [show (0 : ℝ) ≤ 24 * A * (2 * A) ^ 6 by positivity]) (le_max_right _ _)
  have hnn1 : 0 ≤ G * (M : ℝ) / V ^ 2 := by positivity
  have hnn2 : 0 ≤ T * L ^ 6 * (G ^ 7 * (M : ℝ) ^ 4 / V ^ 14) := by positivity
  have hCb : 6 * (2 * A) ^ 6 * (T * L ^ 6 * (G ^ 7 * (M : ℝ) ^ 4 / V ^ 14)) ≤
      C * (T * L ^ 6 * (G ^ 7 * (M : ℝ) ^ 4 / V ^ 14)) := mul_le_mul_of_nonneg_right hC2 hnn2
  have hCa : 0 ≤ C * (G * (M : ℝ) / V ^ 2) := by positivity
  change (W.card : ℝ) ≤ C * (G * (M : ℝ) / V ^ 2 + T * L ^ 6 * (G ^ 7 * (M : ℝ) ^ 4 / V ^ 14))
  linarith

end HalaszWeyl

namespace HuxleyUpper

open Complex Real Filter Set Finset MeasureTheory DensityHypothesis
open scoped Topology

/- ### 1. Divisor Count Bound & Dirichlet Polynomial Power Raising -/

lemma exponent_succ_le_large_prime_rpow (eps : ℝ) (p a : ℕ) (hp : (2 : ℝ) ≤ (p : ℝ) ^ eps) :
    (a : ℝ) + 1 ≤ (p : ℝ) ^ (eps * (a : ℝ)) := by
  have hp_pos : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  have h1 : (a : ℝ) + 1 ≤ (2 : ℝ) ^ a := by
    induction a with
    | zero => norm_num
    | succ n ih =>
      push_cast
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
      rw [pow_succ]
      linarith
  calc (a : ℝ) + 1 ≤ (2 : ℝ) ^ a := h1
    _ ≤ ((p : ℝ) ^ eps) ^ a := pow_le_pow_left₀ (by norm_num) hp a
    _ = (p : ℝ) ^ (eps * (a : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos]

lemma exponent_succ_le_const_mul_two_rpow (eps : ℝ) (heps : 0 < eps) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ a : ℕ, (a : ℝ) + 1 ≤ K * (2 : ℝ) ^ (eps * (a : ℝ)) := by
  have hlog : 0 < eps * Real.log 2 := mul_pos heps (Real.log_pos one_lt_two)
  set K : ℝ := 1 + 1 / (eps * Real.log 2)
  refine ⟨K, by dsimp [K]; linarith [show 0 < 1 / (eps * Real.log 2) by positivity], fun a => ?_⟩
  have hexp : (2 : ℝ) ^ (eps * (a : ℝ)) = Real.exp ((eps * Real.log 2) * (a : ℝ)) := by
    rw [Real.rpow_def_of_pos zero_lt_two]; congr 1; ring
  have hge : 1 + (eps * Real.log 2) * (a : ℝ) ≤ (2 : ℝ) ^ (eps * (a : ℝ)) := by
    rw [hexp]; linarith [Real.add_one_le_exp ((eps * Real.log 2) * (a : ℝ))]
  have ha_nn : 0 ≤ (a : ℝ) := Nat.cast_nonneg a
  have h2_ge : (1 : ℝ) ≤ (2 : ℝ) ^ (eps * (a : ℝ)) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have h1 : (a : ℝ) ≤ (1 / (eps * Real.log 2)) * (2 : ℝ) ^ (eps * (a : ℝ)) := by
    calc (a : ℝ) = (1 / (eps * Real.log 2)) * ((eps * Real.log 2) * (a : ℝ)) := by
          field_simp [hlog.ne']
      _ ≤ (1 / (eps * Real.log 2)) * (2 : ℝ) ^ (eps * (a : ℝ)) := by
          gcongr; linarith
  dsimp [K]
  nlinarith

lemma divisor_count_bound (eps : ℝ) (heps : 0 < eps) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → (ArithmeticFunction.sigma 0 n : ℝ) ≤ C * (n : ℝ) ^ eps := by
  obtain ⟨K, hK, hsmall⟩ := exponent_succ_le_const_mul_two_rpow eps heps
  have htendsto : Tendsto (fun p : ℕ => (p : ℝ) ^ eps) atTop atTop :=
    (tendsto_rpow_atTop heps).comp tendsto_natCast_atTop_atTop
  obtain ⟨B, hB⟩ := eventually_atTop.mp (htendsto.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨K ^ B, one_le_pow₀ hK, fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by omega
  rw [ArithmeticFunction.sigma_zero_apply]
  let smallFactors := n.primeFactors.filter (fun p => p < B)
  have hsmall_card : smallFactors.card ≤ B := by
    have hsub : smallFactors ⊆ Finset.range B := fun p hp =>
      Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
    simpa using Finset.card_le_card hsub
  have hKpow : K ^ smallFactors.card ≤ K ^ B := pow_le_pow_right₀ hK hsmall_card
  have hfactor : ∀ p ∈ n.primeFactors,
      (n.factorization p : ℝ) + 1 ≤
        (if p < B then K else 1) * (p : ℝ) ^ (eps * (n.factorization p : ℝ)) := by
    intro p hp
    have hpPrime : p.Prime := Nat.prime_of_mem_primeFactors hp
    split_ifs with hpB
    · have hpTwo : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpPrime.two_le
      have hexp : 0 ≤ eps * (n.factorization p : ℝ) := mul_nonneg heps.le (Nat.cast_nonneg _)
      exact (hsmall (n.factorization p)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by norm_num) hpTwo hexp) (by linarith))
    · simpa using exponent_succ_le_large_prime_rpow eps p (n.factorization p)
        (hB p (Nat.le_of_not_gt hpB))
  have hprimeProd :
      (∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)) ≤
        K ^ smallFactors.card * (n : ℝ) ^ eps := by
    calc ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1)
        ≤ ∏ p ∈ n.primeFactors,
            ((if p < B then K else 1) * (p : ℝ) ^ (eps * (n.factorization p : ℝ))) :=
          Finset.prod_le_prod (fun _ _ => by positivity) hfactor
      _ = (∏ p ∈ n.primeFactors, (if p < B then K else 1)) *
          ∏ p ∈ n.primeFactors, (p : ℝ) ^ (eps * (n.factorization p : ℝ)) :=
          Finset.prod_mul_distrib
      _ = K ^ smallFactors.card * (n : ℝ) ^ eps := by
          congr 1
          · rw [Finset.prod_ite]; simp [smallFactors]
          · have hrec : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n := by
              simpa [Nat.prod_factorization_eq_prod_primeFactors] using
                Nat.prod_factorization_pow_eq_self hn0
            calc ∏ p ∈ n.primeFactors, (p : ℝ) ^ (eps * (n.factorization p : ℝ))
                = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ eps := by
                  refine Finset.prod_congr rfl fun p _ => ?_
                  rw [mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
              _ = (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) ^ eps := by
                  rw [Real.finsetProd_rpow]; intro p _; positivity
              _ = (n : ℝ) ^ eps := by
                  have hrecR : (∏ p ∈ n.primeFactors, (p : ℝ) ^ n.factorization p) = (n : ℝ) := by
                    exact_mod_cast hrec
                  rw [hrecR]
  rw [Nat.card_divisors hn0]
  push_cast
  exact hprimeProd.trans (mul_le_mul_of_nonneg_right hKpow (by positivity))

noncomputable def powCoeff (N : ℕ) (a : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, m => if m = 1 then 1 else 0
  | k + 1, m => ∑ d ∈ m.divisors, (if N < d ∧ d ≤ 2 * N then a d else 0) * powCoeff N a k (m / d)

lemma powCoeff_one_eq (N : ℕ) (a : ℕ → ℂ) (m : ℕ) :
    powCoeff N a 1 m = if N < m ∧ m ≤ 2 * N then a m else 0 := by
  simp only [powCoeff]
  by_cases hm : m = 0
  · subst hm; simp
  · have hmem : m ∈ m.divisors := Nat.mem_divisors.mpr ⟨dvd_refl m, hm⟩
    rw [Finset.sum_eq_single m]
    · rw [Nat.div_self (Nat.pos_of_ne_zero hm), if_pos rfl, mul_one]
    · intro d hd hdm
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hne : m / d ≠ 1 := by
        intro h1
        have := Nat.mul_div_cancel' hdvd
        rw [h1, mul_one] at this
        exact hdm this
      rw [if_neg hne, mul_zero]
    · intro hnot; exact absurd hmem hnot

lemma powCoeff_support (N : ℕ) (a : ℕ → ℂ) :
    ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, powCoeff N a k m ≠ 0 → N ^ k < m ∧ m ≤ (2 * N) ^ k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro m hm
    rw [powCoeff_one_eq] at hm
    split_ifs at hm with h
    · simpa using h
    · exact absurd rfl hm
  | succ k hk ih =>
    intro m hm
    simp only [powCoeff] at hm
    obtain ⟨d, hd, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    have hmul_ne : (if N < d ∧ d ≤ 2 * N then a d else 0) ≠ 0 ∧ powCoeff N a k (m / d) ≠ 0 :=
      mul_ne_zero_iff.mp hterm
    have hd_rng : N < d ∧ d ≤ 2 * N := by
      by_contra hnot
      rw [if_neg hnot] at hmul_ne
      exact hmul_ne.1 rfl
    have hq_rng := ih (m / d) hmul_ne.2
    have hdm : d * (m / d) = m := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    rw [← hdm, pow_succ', pow_succ']
    constructor
    · exact Nat.mul_lt_mul_of_lt_of_lt hd_rng.1 hq_rng.1
    · exact Nat.mul_le_mul hd_rng.2 hq_rng.2

lemma dirichlet_pow_eq (N : ℕ) (_hN : 1 ≤ N) (a : ℕ → ℂ) (s : ℂ) :
    ∀ k : ℕ, 1 ≤ k →
      (∑ n ∈ Finset.Ioc N (2 * N), a n * (n : ℂ) ^ (-s)) ^ k =
        ∑ m ∈ Finset.Ioc (N ^ k) ((2 * N) ^ k), powCoeff N a k m * (m : ℂ) ^ (-s) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [pow_one]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [powCoeff_one_eq, if_pos (Finset.mem_Ioc.mp hn)]
  | succ k hk ih =>
    rw [pow_succ', ih, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    set S := Finset.Ioc N (2 * N) ×ˢ Finset.Ioc (N ^ k) ((2 * N) ^ k)
    set T := Finset.Ioc (N ^ (k + 1)) ((2 * N) ^ (k + 1))
    have hmaps : ∀ p ∈ S, p.1 * p.2 ∈ T := by
      intro p hp
      have h1 := Finset.mem_Ioc.mp (Finset.mem_product.mp hp).1
      have h2 := Finset.mem_Ioc.mp (Finset.mem_product.mp hp).2
      rw [Finset.mem_Ioc, pow_succ', pow_succ']
      exact ⟨Nat.mul_lt_mul_of_lt_of_lt h1.1 h2.1, Nat.mul_le_mul h1.2 h2.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (f := fun p : ℕ × ℕ =>
      (a p.1 * (p.1 : ℂ) ^ (-s)) * (powCoeff N a k p.2 * (p.2 : ℂ) ^ (-s)))]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hm).1
    have hterm_eq : ∀ p ∈ S.filter (fun p => p.1 * p.2 = m),
        (a p.1 * (p.1 : ℂ) ^ (-s)) * (powCoeff N a k p.2 * (p.2 : ℂ) ^ (-s)) =
        (a p.1 * powCoeff N a k p.2) * (m : ℂ) ^ (-s) := by
      intro p hp
      have hpS := (Finset.mem_filter.mp hp).1
      have hpm := (Finset.mem_filter.mp hp).2
      have hp1 : 0 < p.1 := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp (Finset.mem_product.mp hpS).1).1
      have hp2 : 0 < p.2 := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp (Finset.mem_product.mp hpS).2).1
      have hmul : (p.1 : ℂ) ^ (-s) * (p.2 : ℂ) ^ (-s) = (m : ℂ) ^ (-s) := by
        rw [← hpm, Nat.cast_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast,
          Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      calc (a p.1 * (p.1 : ℂ) ^ (-s)) * (powCoeff N a k p.2 * (p.2 : ℂ) ^ (-s))
          = (a p.1 * powCoeff N a k p.2) * ((p.1 : ℂ) ^ (-s) * (p.2 : ℂ) ^ (-s)) := by ring
        _ = (a p.1 * powCoeff N a k p.2) * (m : ℂ) ^ (-s) := by rw [hmul]
    rw [Finset.sum_congr rfl hterm_eq, ← Finset.sum_mul]
    congr 1
    simp only [powCoeff]
    -- Match sum over filtered product with sum over m.divisors
    have hbij : ∑ p ∈ S.filter (fun p => p.1 * p.2 = m), a p.1 * powCoeff N a k p.2 =
        ∑ d ∈ m.divisors.filter (fun d => (N < d ∧ d ≤ 2 * N) ∧ (N ^ k < m / d ∧ m / d ≤ (2 * N) ^ k)),
          a d * powCoeff N a k (m / d) := by
      refine Finset.sum_nbij (fun p => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        have ⟨hpS, hpm⟩ := Finset.mem_filter.mp hp
        have h1 := Finset.mem_Ioc.mp (Finset.mem_product.mp hpS).1
        have h2 := Finset.mem_Ioc.mp (Finset.mem_product.mp hpS).2
        have hd0 : 0 < p.1 := lt_of_le_of_lt (Nat.zero_le _) h1.1
        have hdiv : m / p.1 = p.2 := by rw [← hpm, Nat.mul_div_cancel_left p.2 hd0]
        exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨⟨p.2, hpm.symm⟩, hm_pos.ne'⟩,
          h1, by rwa [hdiv]⟩
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_coe, Finset.mem_filter] at hp1 hp2
        dsimp only at heq
        have hd0 : 0 < p1.1 := lt_of_le_of_lt (Nat.zero_le _)
          (Finset.mem_Ioc.mp (Finset.mem_product.mp hp1.1).1).1
        have hq : p1.2 = p2.2 := by
          have : p1.1 * p1.2 = p1.1 * p2.2 := by rw [hp1.2, ← hp2.2, heq]
          exact Nat.eq_of_mul_eq_mul_left hd0 this
        exact Prod.ext heq hq
      · intro d hd
        simp only [Finset.mem_coe, Finset.mem_filter] at hd
        have hdvd : d ∣ m := (Nat.mem_divisors.mp hd.1).1
        refine ⟨(d, m / d), ?_, rfl⟩
        simp only [Finset.mem_coe, Finset.mem_filter, S, Finset.mem_product, Finset.mem_Ioc]
        exact ⟨⟨hd.2.1, hd.2.2⟩, Nat.mul_div_cancel' hdvd⟩
      · intro p hp
        have ⟨hpS, hpm⟩ := Finset.mem_filter.mp hp
        have hd0 : 0 < p.1 := lt_of_le_of_lt (Nat.zero_le _)
          (Finset.mem_Ioc.mp (Finset.mem_product.mp hpS).1).1
        rw [← hpm, Nat.mul_div_cancel_left p.2 hd0]
    rw [hbij]
    symm
    rw [← Finset.sum_subset (Finset.filter_subset
      (fun d => (N < d ∧ d ≤ 2 * N) ∧ (N ^ k < m / d ∧ m / d ≤ (2 * N) ^ k)) m.divisors)]
    · refine Finset.sum_congr rfl fun d hd => ?_
      rw [if_pos (Finset.mem_filter.mp hd).2.1]
    · intro d hd hnot
      rw [Finset.mem_filter] at hnot
      by_cases hd1 : N < d ∧ d ≤ 2 * N
      · have hd2 : ¬ (N ^ k < m / d ∧ m / d ≤ (2 * N) ^ k) := fun h => hnot ⟨hd, hd1, h⟩
        have hz : powCoeff N a k (m / d) = 0 := by
          by_contra hne
          exact hd2 (powCoeff_support N a k hk (m / d) hne)
        rw [hz, mul_zero]
      · rw [if_neg hd1, zero_mul]

lemma norm_powCoeff_le (N : ℕ) (a : ℕ → ℂ) (σ δd B Cd : ℝ)
    (hB : 0 ≤ B) (hCd : 1 ≤ Cd) (hδd : 0 < δd)
    (ha : ∀ n : ℕ, 1 ≤ n → ‖a n‖ ≤ B * (n : ℝ) ^ (-σ + δd))
    (hdiv : ∀ m : ℕ, 1 ≤ m → (ArithmeticFunction.sigma 0 m : ℝ) ≤ Cd * (m : ℝ) ^ δd) :
    ∀ k : ℕ, 1 ≤ k → ∀ m : ℕ, 1 ≤ m →
      ‖powCoeff N a k m‖ ≤ B ^ k * Cd ^ k * (m : ℝ) ^ (-σ + (k : ℝ) * δd) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro m hm
    rw [powCoeff_one_eq]
    split_ifs
    · have h1 := ha m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
      calc ‖a m‖ ≤ B * (m : ℝ) ^ (-σ + δd) := h1
        _ ≤ B * Cd * (m : ℝ) ^ (-σ + δd) := by
            have : 0 ≤ B * (m : ℝ) ^ (-σ + δd) := by positivity
            nlinarith
        _ = B ^ 1 * Cd ^ 1 * (m : ℝ) ^ (-σ + ((1 : ℕ) : ℝ) * δd) := by simp
    · rw [norm_zero]; positivity
  | succ k hk ih =>
    intro m hm
    simp only [powCoeff]
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ d ∈ m.divisors,
        ‖(if N < d ∧ d ≤ 2 * N then a d else 0) * powCoeff N a k (m / d)‖ ≤
          B ^ (k + 1) * Cd ^ k * (m : ℝ) ^ (-σ + (k : ℝ) * δd) := by
      intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hq_pos : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hd_pos
      have ha_d : ‖if N < d ∧ d ≤ 2 * N then a d else 0‖ ≤ B * (d : ℝ) ^ (-σ + δd) := by
        split_ifs
        · exact ha d hd_pos
        · rw [norm_zero]; positivity
      have hih := ih (m / d) hq_pos
      have hd_Rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
      have hq_Rpos : (0 : ℝ) < ((m / d : ℕ) : ℝ) := Nat.cast_pos.mpr hq_pos
      have hd_le_k : (d : ℝ) ^ (-σ + δd) ≤ (d : ℝ) ^ (-σ + (k : ℝ) * δd) := by
        refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd_pos) ?_
        have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        nlinarith
      have hmul_pow : (d : ℝ) ^ (-σ + (k : ℝ) * δd) * ((m / d : ℕ) : ℝ) ^ (-σ + (k : ℝ) * δd) =
          (m : ℝ) ^ (-σ + (k : ℝ) * δd) := by
        rw [← Real.mul_rpow hd_Rpos.le hq_Rpos.le]
        congr 1
        exact_mod_cast Nat.mul_div_cancel' hdvd
      rw [norm_mul]
      calc ‖if N < d ∧ d ≤ 2 * N then a d else 0‖ * ‖powCoeff N a k (m / d)‖
          ≤ (B * (d : ℝ) ^ (-σ + δd)) * (B ^ k * Cd ^ k * ((m / d : ℕ) : ℝ) ^ (-σ + (k : ℝ) * δd)) :=
            mul_le_mul ha_d hih (norm_nonneg _) (by positivity)
        _ ≤ (B * (d : ℝ) ^ (-σ + (k : ℝ) * δd)) *
              (B ^ k * Cd ^ k * ((m / d : ℕ) : ℝ) ^ (-σ + (k : ℝ) * δd)) := by
            gcongr
        _ = B ^ (k + 1) * Cd ^ k *
              ((d : ℝ) ^ (-σ + (k : ℝ) * δd) * ((m / d : ℕ) : ℝ) ^ (-σ + (k : ℝ) * δd)) := by
            rw [pow_succ']; ring
        _ = B ^ (k + 1) * Cd ^ k * (m : ℝ) ^ (-σ + (k : ℝ) * δd) := by rw [hmul_pow]
    calc ∑ d ∈ m.divisors, ‖(if N < d ∧ d ≤ 2 * N then a d else 0) * powCoeff N a k (m / d)‖
        ≤ ∑ _d ∈ m.divisors, (B ^ (k + 1) * Cd ^ k * (m : ℝ) ^ (-σ + (k : ℝ) * δd)) :=
          Finset.sum_le_sum hterm
      _ = (ArithmeticFunction.sigma 0 m : ℝ) * (B ^ (k + 1) * Cd ^ k * (m : ℝ) ^ (-σ + (k : ℝ) * δd)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ArithmeticFunction.sigma_zero_apply]
      _ ≤ (Cd * (m : ℝ) ^ δd) * (B ^ (k + 1) * Cd ^ k * (m : ℝ) ^ (-σ + (k : ℝ) * δd)) :=
          mul_le_mul_of_nonneg_right (hdiv m hm) (by positivity)
      _ = B ^ (k + 1) * Cd ^ (k + 1) * ((m : ℝ) ^ (-σ + (k : ℝ) * δd) * (m : ℝ) ^ δd) := by
          rw [pow_succ']; ring
      _ = B ^ (k + 1) * Cd ^ (k + 1) * (m : ℝ) ^ (-σ + ((k + 1 : ℕ) : ℝ) * δd) := by
          rw [← Real.rpow_add hm_pos]
          congr 2; push_cast; ring

/- ### 2. Phragmen-Lindelof Real-Part Shift (beta-Removal) -/

lemma beta_shift_dirichlet {N : ℕ} (_hN : 1 ≤ N) (d : ℕ → ℂ) {σ A Mtot H R : ℝ}
    (hσ : 0 ≤ σ) (hA : 0 < A) (hH : 0 < H) (hR : 0 < R) (k : ℕ)
    (hMtot : ∑ n ∈ Finset.Ioc N (2 * N), ‖d n‖ ≤ Mtot)
    (hHR : Mtot * (H / R) ^ k ≤ (3 / 4) * A)
    (hHk : (3 / 4 : ℝ) < (H / (H + 1)) ^ k)
    {ρ : ℂ} (hρ1 : σ ≤ ρ.re) (hρ2 : ρ.re ≤ σ + 1)
    (hdet : A ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), d n * (n : ℂ) ^ (-ρ)‖) :
    ∃ γ' : ℝ, |ρ.im - γ'| ≤ R ∧
      (3 / 4) * A ≤
        ‖∑ n ∈ Finset.Ioc N (2 * N), d n * (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (γ' : ℂ)))‖ := by
  by_contra hNo
  push Not at hNo
  set z : ℂ := (σ : ℂ) + Complex.I * (ρ.im : ℂ)
  set a : ℝ := ρ.re - σ
  have ha0 : 0 ≤ a := by dsimp [a]; linarith
  have ha1 : a ≤ 1 := by dsimp [a]; linarith
  have hza : z + (a : ℂ) = ρ := by
    apply Complex.ext
    · simp [z, a]
    · simp [z, a]
  set D : ℂ → ℂ := fun w => ∑ n ∈ Finset.Ioc N (2 * N), d n * (n : ℂ) ^ (-w)
  have hDDiff : Differentiable ℂ D := by
    refine Differentiable.fun_sum fun n hn => ?_
    have hn0 : (n : ℂ) ≠ 0 := by
      have : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1
      exact Nat.cast_ne_zero.mpr this.ne'
    exact (differentiable_const _).mul (differentiable_id.neg.const_cpow (Or.inl hn0))
  have hDLeM : ∀ w : ℂ, 0 ≤ w.re → ‖D w‖ ≤ Mtot := by
    intro w hw
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n hn => ?_).trans hMtot)
    have hn1 : 1 ≤ n := lt_of_le_of_lt (Nat.zero_le _) (Finset.mem_Ioc.mp hn).1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hn1, Complex.neg_re]
    have hpow : (n : ℝ) ^ (-w.re) ≤ 1 := by
      calc (n : ℝ) ^ (-w.re) ≤ (n : ℝ) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by linarith)
        _ = 1 := Real.rpow_zero _
    exact mul_le_of_le_one_right (norm_nonneg _) hpow
  set loc : ℂ → ℂ := fun u => ((H : ℂ) / ((H : ℂ) + u)) ^ k * D (z + u)
  have hLocNorm1 : ∀ u : ℂ, 0 ≤ u.re → ‖((H : ℂ) / ((H : ℂ) + u)) ^ k‖ ≤ 1 := by
    intro u hu
    rw [norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH]
    have hden : H ≤ ‖(H : ℂ) + u‖ := by
      have := Complex.abs_re_le_norm ((H : ℂ) + u)
      have hre : ((H : ℂ) + u).re = H + u.re := by simp
      rw [hre, abs_of_pos (by linarith)] at this; linarith
    exact pow_le_one₀ (by positivity) ((div_le_one (by linarith)).mpr hden)
  have hLocLeM : ∀ u : ℂ, 0 ≤ u.re → ‖loc u‖ ≤ Mtot := by
    intro u hu
    dsimp [loc]
    rw [norm_mul]
    have hzu : 0 ≤ (z + u).re := by simp [z]; linarith
    have hMnn : 0 ≤ Mtot := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) hMtot
    calc ‖((H : ℂ) / ((H : ℂ) + u)) ^ k‖ * ‖D (z + u)‖
        ≤ 1 * Mtot := mul_le_mul (hLocNorm1 u hu) (hDLeM (z + u) hzu) (norm_nonneg _) zero_le_one
      _ = Mtot := one_mul _
  have hBoundary : ∀ y : ℝ, ‖loc ((y : ℂ) * Complex.I)‖ ≤ (3 / 4) * A := by
    intro y
    dsimp [loc]
    rw [norm_mul]
    by_cases hy : |y| ≤ R
    · have hzy : z + (y : ℂ) * Complex.I = (σ : ℂ) + Complex.I * ((ρ.im + y : ℝ) : ℂ) := by
        dsimp [z]; push_cast; ring
      have hlt := hNo (ρ.im + y) (by simpa [sub_add_cancel_left, abs_neg] using hy)
      rw [hzy]
      calc ‖((H : ℂ) / ((H : ℂ) + (y : ℂ) * Complex.I)) ^ k‖ * ‖D ((σ : ℂ) + Complex.I * ((ρ.im + y : ℝ) : ℂ))‖
          ≤ 1 * ((3 / 4) * A) := mul_le_mul (hLocNorm1 _ (by simp)) hlt.le (norm_nonneg _) zero_le_one
        _ = (3 / 4) * A := one_mul _
    · have hyR : R ≤ |y| := (lt_of_not_ge hy).le
      have hBndLoc : ‖((H : ℂ) / ((H : ℂ) + (y : ℂ) * Complex.I)) ^ k‖ ≤ (H / R) ^ k := by
        rw [norm_pow, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH]
        have hden : |y| ≤ ‖(H : ℂ) + (y : ℂ) * Complex.I‖ := by
          have := Complex.abs_im_le_norm ((H : ℂ) + (y : ℂ) * Complex.I)
          simpa using this
        exact pow_le_pow_left₀ (by positivity)
          (div_le_div_of_nonneg_left hH.le hR (hyR.trans hden)) k
      calc ‖((H : ℂ) / ((H : ℂ) + (y : ℂ) * Complex.I)) ^ k‖ * ‖D (z + (y : ℂ) * Complex.I)‖
          ≤ (H / R) ^ k * Mtot :=
            mul_le_mul hBndLoc (hDLeM (z + (y : ℂ) * Complex.I) (by simp [z]; linarith))
              (norm_nonneg _) (by positivity)
        _ = Mtot * (H / R) ^ k := by ring
        _ ≤ (3 / 4) * A := hHR
  have hPL : ‖loc (a : ℂ)‖ ≤ (3 / 4) * A := by
    apply PhragmenLindelof.right_half_plane_of_bounded_on_real (f := loc)
    · apply DifferentiableOn.diffContOnCl
      intro u hu
      rw [Complex.closure_setOfPred_lt_re] at hu
      change 0 ≤ u.re at hu
      have hne : (H : ℂ) + u ≠ 0 := by
        intro h; have := congrArg Complex.re h; simp at this; linarith
      dsimp [loc]
      exact ((((differentiableAt_const (c := (H : ℂ))).div
        ((differentiableAt_const (c := (H : ℂ))).add differentiableAt_id) hne).pow k).mul
          (hDDiff (z + u) |>.comp u ((differentiableAt_const z).add differentiableAt_id))).differentiableWithinAt
    · refine ⟨1, by norm_num, 0, ?_⟩
      apply Asymptotics.IsBigO.of_bound Mtot
      have hopen : ∀ᶠ u in (Bornology.cobounded ℂ ⊓ Filter.principal {u : ℂ | 0 < u.re}),
          0 < u.re := Filter.le_principal_iff.mp inf_le_right
      filter_upwards [hopen] with u hu
      simp only [zero_mul, Real.exp_zero, norm_one, mul_one]
      exact hLocLeM u hu.le
    · refine ⟨Mtot, ?_⟩
      rw [eventually_map]
      exact Filter.eventually_atTop.mpr ⟨0, fun x hx => hLocLeM (x : ℂ) (by simpa using hx)⟩
    · exact hBoundary
    · simpa using ha0
  have hHa : (H / (H + 1)) ^ k ≤ ‖((H : ℂ) / ((H : ℂ) + (a : ℂ))) ^ k‖ := by
    rw [norm_pow, norm_div, ← Complex.ofReal_add, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hH, abs_of_pos (by linarith)]
    exact pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_left hH.le (by linarith) (by linarith)) k
  dsimp [loc] at hPL
  rw [norm_mul, hza] at hPL
  have hStrict : (3 / 4) * A < ‖((H : ℂ) / ((H : ℂ) + (a : ℂ))) ^ k‖ * ‖D ρ‖ := by
    calc (3 / 4) * A < (H / (H + 1)) ^ k * A := by gcongr
      _ ≤ ‖((H : ℂ) / ((H : ℂ) + (a : ℂ))) ^ k‖ * ‖D ρ‖ :=
          mul_le_mul hHa hdet hA.le (by positivity)
  linarith

/- ### 3. Elementary Algebraic & Asymptotic Helpers for (9/10, 1] -/

lemma rpow_dominates_log_pow (α : ℝ) (hα : 0 < α) (p : ℕ) (K : ℝ) :
    ∃ T0 : ℝ, 2 ≤ T0 ∧ ∀ T : ℝ, T0 ≤ T → K * (Real.log (4 * T)) ^ p ≤ T ^ α := by
  set b : ℝ := α / (2 * ((p + 1 : ℕ) : ℝ))
  have hb_pos : 0 < b := by dsimp [b]; positivity
  set C0 : ℝ := max 1 |K| * ((4 : ℝ) ^ (b * (p : ℝ)) / b ^ p)
  have hC0_pos : 0 < C0 := by dsimp [C0]; positivity
  set T0 : ℝ := max 2 (C0 ^ (2 / α))
  refine ⟨T0, le_max_left _ _, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hT_pos : 0 < T := by linarith
  have h4T_pos : 0 < 4 * T := by linarith
  have hlog_le : Real.log (4 * T) ≤ (4 * T) ^ b / b := by
    have h1 : Real.log ((4 * T) ^ b) ≤ (4 * T) ^ b - 1 :=
      Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h4T_pos b)
    rw [Real.log_rpow h4T_pos] at h1
    rw [le_div_iff₀ hb_pos]
    linarith
  have hlog_pow : (Real.log (4 * T)) ^ p ≤ ((4 : ℝ) ^ (b * (p : ℝ)) / b ^ p) * T ^ (α / 2) := by
    have h1 : (Real.log (4 * T)) ^ p ≤ ((4 * T) ^ b / b) ^ p :=
      pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le p
    rw [div_pow, Real.mul_rpow (by norm_num) hT_pos.le, mul_pow,
      ← Real.rpow_natCast ((4 : ℝ) ^ b), ← Real.rpow_mul (by norm_num),
      ← Real.rpow_natCast (T ^ b), ← Real.rpow_mul hT_pos.le] at h1
    have hbp : b * (p : ℝ) ≤ α / 2 := by
      dsimp [b]
      have hp1 : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := by positivity
      have hle : (p : ℝ) ≤ ((p + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ p
      calc α / (2 * ((p + 1 : ℕ) : ℝ)) * (p : ℝ)
          ≤ α / (2 * ((p + 1 : ℕ) : ℝ)) * ((p + 1 : ℕ) : ℝ) := by gcongr
        _ = α / 2 := by field_simp [hp1.ne']
    have hTp : T ^ (b * (p : ℝ)) ≤ T ^ (α / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hbp
    calc (Real.log (4 * T)) ^ p
        ≤ (4 : ℝ) ^ (b * (p : ℝ)) * T ^ (b * (p : ℝ)) / b ^ p := h1
      _ = ((4 : ℝ) ^ (b * (p : ℝ)) / b ^ p) * T ^ (b * (p : ℝ)) := by ring
      _ ≤ ((4 : ℝ) ^ (b * (p : ℝ)) / b ^ p) * T ^ (α / 2) :=
          mul_le_mul_of_nonneg_left hTp (by positivity)
  have hC0_le : C0 ≤ T ^ (α / 2) := by
    have h1 : C0 ^ (2 / α) ≤ T := (le_max_right _ _).trans hT
    have h2 : (C0 ^ (2 / α)) ^ (α / 2) ≤ T ^ (α / 2) :=
      Real.rpow_le_rpow (by positivity) h1 (by positivity)
    rw [← Real.rpow_mul hC0_pos.le] at h2
    have hcancel : (2 / α) * (α / 2) = 1 := by field_simp [hα.ne']
    rwa [hcancel, Real.rpow_one] at h2
  have hK_le : K ≤ max 1 |K| := (le_abs_self K).trans (le_max_right _ _)
  calc K * (Real.log (4 * T)) ^ p
      ≤ max 1 |K| * (((4 : ℝ) ^ (b * (p : ℝ)) / b ^ p) * T ^ (α / 2)) :=
        mul_le_mul hK_le hlog_pow (pow_nonneg (Real.log_nonneg (by linarith)) p) (by positivity)
    _ = C0 * T ^ (α / 2) := by dsimp [C0]; ring
    _ ≤ T ^ (α / 2) * T ^ (α / 2) := mul_le_mul_of_nonneg_right hC0_le (by positivity)
    _ = T ^ α := by rw [← Real.rpow_add hT_pos]; congr 1; ring

lemma sum_Ioc_dyadic_pow (N k : ℕ) (hN : 1 ≤ N) :
    Finset.Ioc (N ^ k) ((2 * N) ^ k) =
      (Finset.range k).biUnion (fun r => Finset.Ioc (2 ^ r * N ^ k) (2 * (2 ^ r * N ^ k))) := by
  ext m
  simp only [Finset.mem_Ioc, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · intro ⟨hlo, hhi⟩
    have hNk_pos : 0 < N ^ k := pow_pos (by omega) k
    have hq_ge1 : 1 ≤ (m - 1) / N ^ k := by
      have : N ^ k ≤ m - 1 := by omega
      exact (Nat.le_div_iff_mul_le hNk_pos).mpr (by simpa using this)
    set r := Nat.log 2 ((m - 1) / N ^ k)
    have h2r_le : 2 ^ r ≤ (m - 1) / N ^ k := Nat.pow_log_le_self 2 (by omega)
    have h2r_gt : (m - 1) / N ^ k < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have hr_lt : r < k := by
      by_contra hge
      have hge' : k ≤ r := Nat.le_of_not_lt hge
      have h2k : 2 ^ k ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hge'
      have h1 : 2 ^ k * N ^ k ≤ (m - 1) / N ^ k * N ^ k := Nat.mul_le_mul_right _ (h2k.trans h2r_le)
      have h2 : (m - 1) / N ^ k * N ^ k ≤ m - 1 := Nat.div_mul_le_self (m - 1) (N ^ k)
      rw [← mul_pow] at h1
      omega
    refine ⟨r, hr_lt, ?_, ?_⟩
    · have h1 : 2 ^ r * N ^ k ≤ (m - 1) / N ^ k * N ^ k := Nat.mul_le_mul_right _ h2r_le
      have h2 : (m - 1) / N ^ k * N ^ k ≤ m - 1 := Nat.div_mul_le_self (m - 1) (N ^ k)
      omega
    · have h1 : (m - 1) / N ^ k + 1 ≤ 2 ^ (r + 1) := h2r_gt
      have h2 : m - 1 < ((m - 1) / N ^ k + 1) * N ^ k := by
        have := Nat.lt_div_mul_add (a := m - 1) hNk_pos
        linarith
      have h3 : ((m - 1) / N ^ k + 1) * N ^ k ≤ 2 ^ (r + 1) * N ^ k := Nat.mul_le_mul_right _ h1
      have h4 : 2 ^ (r + 1) * N ^ k = 2 * (2 ^ r * N ^ k) := by rw [pow_succ']; ring
      omega
  · rintro ⟨r, hr, hlo, hhi⟩
    have h1 : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    have h2 : 2 * 2 ^ r ≤ 2 ^ k := by
      rw [← pow_succ']
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    constructor
    · have : N ^ k ≤ 2 ^ r * N ^ k := Nat.le_mul_of_pos_left _ h1
      omega
    · calc m ≤ 2 * (2 ^ r * N ^ k) := hhi
        _ = (2 * 2 ^ r) * N ^ k := by ring
        _ ≤ 2 ^ k * N ^ k := Nat.mul_le_mul_right _ h2
        _ = (2 * N) ^ k := (mul_pow 2 N k).symm

lemma disjoint_Ioc_dyadic_pow (N k : ℕ) :
    Set.PairwiseDisjoint (Finset.range k : Set ℕ)
      (fun r => Finset.Ioc (2 ^ r * N ^ k) (2 * (2 ^ r * N ^ k))) := by
  intro r1 _ r2 _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro m hm1 hm2
  simp only [Finset.mem_Ioc] at hm1 hm2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : 2 * 2 ^ r1 ≤ 2 ^ r2 := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 * (2 ^ r1 * N ^ k) ≤ 2 ^ r2 * N ^ k := by
      calc 2 * (2 ^ r1 * N ^ k) = (2 * 2 ^ r1) * N ^ k := by ring
        _ ≤ 2 ^ r2 * N ^ k := Nat.mul_le_mul_right _ this
    omega
  · have : 2 * 2 ^ r2 ≤ 2 ^ r1 := by
      rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 * (2 ^ r2 * N ^ k) ≤ 2 ^ r1 * N ^ k := by
      calc 2 * (2 ^ r2 * N ^ k) = (2 * 2 ^ r2) * N ^ k := by ring
        _ ≤ 2 ^ r1 * N ^ k := Nat.mul_le_mul_right _ this
    omega

/- ### 4. Single Dyadic Block Bound via Power Raising + Halasz-Weyl -/

lemma exponent_budget_9_10 {σ δ : ℝ} (hσ1 : 9 / 10 < σ) (hσ2 : σ ≤ 1)
    (hδ0 : 0 < δ) (hδ_hi : δ ≤ 1 / 5000) :
    let U := 3 / (2 * (3 * σ - 1))
    let LW := (6 * σ - 4) / ((14 * σ - 11) * (3 * σ - 1))
    let α := 1 / (6 * σ - 3)
    0 < 3 * σ - 1 ∧ 0 < 14 * σ - 11 ∧ 0 < 6 * σ - 3 ∧ 0 < 6 * σ - 4 ∧
    (α + 2 * δ) * (1 + δ) ≤ U / 2 ∧
    LW ≤ (2 / 3) * U ∧
    U ≤ 1 ∧
    α + 2 * δ ≤ 1 ∧
    δ ≤ α + 2 * δ ∧
    U * (2 - 2 * σ) = 3 * (1 - σ) / (3 * σ - 1) ∧
    1 + LW * (11 - 14 * σ) = 3 * (1 - σ) / (3 * σ - 1) ∧
    11 - 14 * σ + 7 * δ < 0 ∧
    3 / 10 < 2 * σ - 3 / 2 ∧
    (α + 2 * δ) * (σ - 1 / 2) = 1 / 6 + 2 * δ * (σ - 1 / 2) := by
  intro U LW α
  have h1 : 0 < 3 * σ - 1 := by linarith
  have h2 : 0 < 14 * σ - 11 := by linarith
  have h3 : 0 < 6 * σ - 3 := by linarith
  have h4 : 0 < 6 * σ - 4 := by linarith
  have hU_le1 : U ≤ 1 := by
    dsimp [U]; rw [div_le_one (by linarith)]; linarith
  have hα_hi : α ≤ 5 / 12 := by
    dsimp [α]; rw [div_le_div_iff₀ h3 (by norm_num)]; linarith
  have hα_lo : 1 / 3 ≤ α := by
    dsimp [α]; rw [div_le_div_iff₀ (by norm_num) h3]; linarith
  have hmargin : (α + 2 * δ) * (1 + δ) ≤ U / 2 := by
    have hdiff : U / 2 - α = (6 * σ - 5) / (4 * (3 * σ - 1) * (6 * σ - 3)) := by
      dsimp [U, α]
      rw [div_div, div_sub_div _ _ (by positivity) h3.ne', div_eq_div_iff (by positivity) (by positivity)]
      ring
    have hge : (1 / 60 : ℝ) ≤ U / 2 - α := by
      rw [hdiff, div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith
    have hsmall : (α + 2 * δ) * (1 + δ) - α ≤ 3 * δ := by
      have : (α + 2 * δ) * (1 + δ) - α = δ * (2 + α + 2 * δ) := by ring
      rw [this]; nlinarith
    linarith
  have hLW_le : LW ≤ (2 / 3) * U := by
    have h23U : (2 / 3) * U = 1 / (3 * σ - 1) := by
      dsimp [U]
      rw [div_mul_div_comm, div_eq_div_iff (by positivity) h1.ne']
      ring
    rw [h23U]
    dsimp [LW]
    rw [div_le_div_iff₀ (by positivity) h1]
    nlinarith
  have hUeq : U * (2 - 2 * σ) = 3 * (1 - σ) / (3 * σ - 1) := by
    dsimp [U]
    rw [div_mul_eq_mul_div, div_eq_div_iff (by positivity) h1.ne']
    ring
  have hLWeq : 1 + LW * (11 - 14 * σ) = 3 * (1 - σ) / (3 * σ - 1) := by
    dsimp [LW]
    rw [div_mul_eq_mul_div, one_add_div (by positivity), div_eq_div_iff (by positivity) h1.ne']
    ring
  have hαeq : (α + 2 * δ) * (σ - 1 / 2) = 1 / 6 + 2 * δ * (σ - 1 / 2) := by
    dsimp [α]
    have hpart : (1 / (6 * σ - 3)) * (σ - 1 / 2) = 1 / 6 := by
      rw [div_mul_eq_mul_div, div_eq_div_iff h3.ne' (by norm_num)]; ring
    linarith [show (1 / (6 * σ - 3) + 2 * δ) * (σ - 1 / 2) =
      (1 / (6 * σ - 3)) * (σ - 1 / 2) + 2 * δ * (σ - 1 / 2) by ring]
  refine ⟨h1, h2, h3, h4, hmargin, hLW_le, hU_le1, by linarith, by linarith,
    hUeq, hLWeq, by linarith, by linarith, hαeq⟩

lemma single_block_pow_dyadic_bound {CHW : ℝ} (hCHW_pos : 0 < CHW)
    (hCHW : ∀ (M : ℕ) (a : ℕ → ℂ) (T V : ℝ) (W : Finset ℝ),
      1 ≤ M → 2 ≤ T → 0 < V →
      (∀ t ∈ W, T ≤ t ∧ t ≤ 2 * T) →
      (∀ t1 ∈ W, ∀ t2 ∈ W, t1 ≠ t2 → 1 ≤ |t1 - t2|) →
      (∀ t ∈ W, V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖) →
      let G := ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2
      (W.card : ℝ) ≤
        CHW * (G * (M : ℝ) / V ^ 2 +
          T * (Real.log (T + 2)) ^ 6 * (G ^ 7 * (M : ℝ) ^ 4 / V ^ 14)))
    {δ Cb : ℝ} (hδ0 : 0 < δ) (hδ_hi : δ ≤ 1 / 5000) (hCb_pos : 0 ≤ Cb)
    {Kmax Mr : ℕ} (hMr1 : 1 ≤ Mr)
    {σ T V : ℝ} (hσ1 : 9 / 10 < σ) (hσ2 : σ ≤ 1) (hT : 100 ≤ T) (hV_pos : 0 < V)
    (hMr_lo : T ^ ((6 * σ - 4) / ((14 * σ - 11) * (3 * σ - 1))) ≤ (Mr : ℝ))
    (hMr_hi : (Mr : ℝ) ≤ (2 : ℝ) ^ Kmax * T ^ (3 / (2 * (3 * σ - 1))))
    (hinvV : 1 / V ≤ (Kmax : ℝ) * 12 ^ Kmax * (Real.log (4 * T)) ^ Kmax)
    (b : ℕ → ℂ) (hb_bd : ∀ m : ℕ, 1 ≤ m → ‖b m‖ ≤ Cb * (m : ℝ) ^ (-σ + δ / 2))
    (Ur : Finset ℕ) (γ : ℕ → ℝ)
    (hγ_rng : ∀ m ∈ Ur, (m : ℝ) ≤ γ m ∧ γ m ≤ (m : ℝ) + 1 ∧ T / 2 ≤ γ m ∧ γ m ≤ 3 * T)
    (hγ_val : ∀ m ∈ Ur,
      V ≤ ‖∑ q ∈ Finset.Ioc Mr (2 * Mr), b q * (q : ℂ) ^ (-(Complex.I * (γ m : ℂ)))‖) :
    (Ur.card : ℝ) ≤
      (6 * CHW *
        ((4 * Cb ^ 2 * (2 : ℝ) ^ (2 * Kmax) * ((Kmax : ℝ) ^ 2 * 12 ^ (2 * Kmax))) +
          2 * (4 * Cb ^ 2) ^ 7 * (2 : ℝ) ^ (7 * Kmax) * ((Kmax : ℝ) ^ 14 * 12 ^ (14 * Kmax)))) *
        (Real.log (4 * T)) ^ (14 * Kmax + 6) *
        T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ) := by
  have hT_pos : 0 < T := by linarith
  have hMr_pos : (0 : ℝ) < (Mr : ℝ) := Nat.cast_pos.mpr hMr1
  have hbud := exponent_budget_9_10 hσ1 hσ2 hδ0 hδ_hi
  set U : ℝ := 3 / (2 * (3 * σ - 1))
  set LW : ℝ := (6 * σ - 4) / ((14 * σ - 11) * (3 * σ - 1))
  set G : ℝ := ∑ q ∈ Finset.Ioc Mr (2 * Mr), ‖b q‖ ^ 2
  have hG_le : G ≤ 4 * Cb ^ 2 * (Mr : ℝ) ^ (1 - 2 * σ + δ) := by
    have hq_bd : ∀ q ∈ Finset.Ioc Mr (2 * Mr),
        ‖b q‖ ^ 2 ≤ 4 * Cb ^ 2 * (Mr : ℝ) ^ (-2 * σ + δ) := by
      intro q hq
      simp only [Finset.mem_Ioc] at hq
      have hq1 : 1 ≤ q := by omega
      have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
      have h1 := hb_bd q hq1
      have hq_pow : (q : ℝ) ^ (-σ + δ / 2) ≤ 2 * (Mr : ℝ) ^ (-σ + δ / 2) := by
        rw [Real.rpow_add hq_pos, Real.rpow_add hMr_pos]
        have ha : (q : ℝ) ^ (-σ) ≤ (Mr : ℝ) ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos hMr_pos (by exact_mod_cast hq.1.le) (by linarith)
        have hb1 : (q : ℝ) ^ (δ / 2) ≤ (2 * (Mr : ℝ)) ^ (δ / 2) :=
          Real.rpow_le_rpow hq_pos.le (by exact_mod_cast hq.2) (by positivity)
        have h2d : (2 : ℝ) ^ (δ / 2) ≤ 2 := by
          calc (2 : ℝ) ^ (δ / 2) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 2 := Real.rpow_one 2
        rw [Real.mul_rpow (by norm_num) hMr_pos.le] at hb1
        calc (q : ℝ) ^ (-σ) * (q : ℝ) ^ (δ / 2)
            ≤ (Mr : ℝ) ^ (-σ) * ((2 : ℝ) ^ (δ / 2) * (Mr : ℝ) ^ (δ / 2)) :=
              mul_le_mul ha hb1 (by positivity) (by positivity)
          _ ≤ (Mr : ℝ) ^ (-σ) * (2 * (Mr : ℝ) ^ (δ / 2)) := by gcongr
          _ = 2 * ((Mr : ℝ) ^ (-σ) * (Mr : ℝ) ^ (δ / 2)) := by ring
      have hsq_le : ‖b q‖ ^ 2 ≤ (Cb * (2 * (Mr : ℝ) ^ (-σ + δ / 2))) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) (h1.trans ?_) 2
        exact mul_le_mul_of_nonneg_left hq_pow hCb_pos
      refine hsq_le.trans_eq ?_
      rw [mul_pow, mul_pow, ← Real.rpow_natCast ((Mr : ℝ) ^ _), ← Real.rpow_mul hMr_pos.le]
      have hexp : (-σ + δ / 2) * ((2 : ℕ) : ℝ) = -2 * σ + δ := by push_cast; ring
      rw [hexp]; ring
    calc G ≤ ∑ _q ∈ Finset.Ioc Mr (2 * Mr), (4 * Cb ^ 2 * (Mr : ℝ) ^ (-2 * σ + δ)) :=
          Finset.sum_le_sum hq_bd
      _ = (Mr : ℝ) * (4 * Cb ^ 2 * (Mr : ℝ) ^ (-2 * σ + δ)) := by
          rw [Finset.sum_const, Nat.card_Ioc, show 2 * Mr - Mr = Mr by omega, nsmul_eq_mul]
      _ = 4 * Cb ^ 2 * ((Mr : ℝ) ^ (1 : ℝ) * (Mr : ℝ) ^ (-2 * σ + δ)) := by
          rw [Real.rpow_one]; ring
      _ = 4 * Cb ^ 2 * (Mr : ℝ) ^ (1 - 2 * σ + δ) := by
          rw [← Real.rpow_add hMr_pos]; congr 2; ring
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (4 * T) := by
    have h1 : Real.exp 1 ≤ 4 * T := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hterm1 : G * (Mr : ℝ) / V ^ 2 ≤
      (4 * Cb ^ 2 * (2 : ℝ) ^ (2 * Kmax) * ((Kmax : ℝ) ^ 2 * 12 ^ (2 * Kmax))) *
        (Real.log (4 * T)) ^ (14 * Kmax + 6) * T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ) := by
    have hGM : G * (Mr : ℝ) ≤ 4 * Cb ^ 2 * (Mr : ℝ) ^ (2 - 2 * σ + δ) := by
      calc G * (Mr : ℝ) ≤ (4 * Cb ^ 2 * (Mr : ℝ) ^ (1 - 2 * σ + δ)) * (Mr : ℝ) := by gcongr
        _ = 4 * Cb ^ 2 * ((Mr : ℝ) ^ (1 - 2 * σ + δ) * (Mr : ℝ) ^ (1 : ℝ)) := by
            rw [Real.rpow_one]; ring
        _ = 4 * Cb ^ 2 * (Mr : ℝ) ^ (2 - 2 * σ + δ) := by
            rw [← Real.rpow_add hMr_pos]; congr 2; ring
    have hMr_pow : (Mr : ℝ) ^ (2 - 2 * σ + δ) ≤
        (2 : ℝ) ^ (2 * Kmax) * T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ) := by
      have hexp_pos : 0 ≤ 2 - 2 * σ + δ := by linarith
      have hexp_le2 : 2 - 2 * σ + δ ≤ 2 := by linarith
      calc (Mr : ℝ) ^ (2 - 2 * σ + δ)
          ≤ ((2 : ℝ) ^ Kmax * T ^ U) ^ (2 - 2 * σ + δ) :=
            Real.rpow_le_rpow hMr_pos.le hMr_hi hexp_pos
        _ = ((2 : ℝ) ^ Kmax) ^ (2 - 2 * σ + δ) * (T ^ U) ^ (2 - 2 * σ + δ) :=
            Real.mul_rpow (by positivity) (by positivity)
        _ ≤ ((2 : ℝ) ^ Kmax) ^ (2 : ℝ) * T ^ (U * (2 - 2 * σ + δ)) := by
            rw [← Real.rpow_mul hT_pos.le]
            gcongr
            exact one_le_pow₀ (by norm_num)
        _ = (2 : ℝ) ^ (2 * Kmax) * T ^ (U * (2 - 2 * σ) + U * δ) := by
            rw [Real.rpow_two, ← pow_mul, mul_comm Kmax 2]; congr 2; ring
        _ ≤ (2 : ℝ) ^ (2 * Kmax) * T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ) := by
            rw [hbud.2.2.2.2.2.2.2.2.2.1]
            gcongr
            · linarith
            · have := hbud.2.2.2.2.2.2.1; nlinarith
    have hV2 : 1 / V ^ 2 ≤ ((Kmax : ℝ) ^ 2 * 12 ^ (2 * Kmax)) * (Real.log (4 * T)) ^ (14 * Kmax + 6) := by
      have hsq : (1 / V) ^ 2 ≤ ((Kmax : ℝ) * 12 ^ Kmax * (Real.log (4 * T)) ^ Kmax) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hinvV 2
      rw [one_div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul] at hsq
      have hlog_pow : (Real.log (4 * T)) ^ (Kmax * 2) ≤ (Real.log (4 * T)) ^ (14 * Kmax + 6) :=
        pow_le_pow_right₀ hlog_ge1 (by omega)
      have h12_eq : (12 : ℝ) ^ (Kmax * 2) = 12 ^ (2 * Kmax) := by rw [mul_comm]
      calc 1 / V ^ 2 ≤ (Kmax : ℝ) ^ 2 * 12 ^ (Kmax * 2) * (Real.log (4 * T)) ^ (Kmax * 2) := hsq
        _ = (Kmax : ℝ) ^ 2 * 12 ^ (2 * Kmax) * (Real.log (4 * T)) ^ (Kmax * 2) := by rw [h12_eq]
        _ ≤ (Kmax : ℝ) ^ 2 * 12 ^ (2 * Kmax) * (Real.log (4 * T)) ^ (14 * Kmax + 6) := by gcongr
    calc G * (Mr : ℝ) / V ^ 2 = (G * (Mr : ℝ)) * (1 / V ^ 2) := by ring
      _ ≤ (4 * Cb ^ 2 * ((2 : ℝ) ^ (2 * Kmax) * T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ))) *
            (((Kmax : ℝ) ^ 2 * 12 ^ (2 * Kmax)) * (Real.log (4 * T)) ^ (14 * Kmax + 6)) :=
          mul_le_mul (hGM.trans (mul_le_mul_of_nonneg_left hMr_pow (by positivity))) hV2
            (by positivity) (by positivity)
      _ = _ := by ring
  have hterm2 : ∀ Ts : ℝ, 0 ≤ Ts → Ts ≤ 2 * T →
      Ts * (Real.log (Ts + 2)) ^ 6 * (G ^ 7 * (Mr : ℝ) ^ 4 / V ^ 14) ≤
        (2 * (4 * Cb ^ 2) ^ 7 * (2 : ℝ) ^ (7 * Kmax) * ((Kmax : ℝ) ^ 14 * 12 ^ (14 * Kmax))) *
          (Real.log (4 * T)) ^ (14 * Kmax + 6) * T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ) := by
    intro Ts hTs0 hTs
    have hG7 : G ^ 7 * (Mr : ℝ) ^ 4 ≤ (4 * Cb ^ 2) ^ 7 * (Mr : ℝ) ^ (11 - 14 * σ + 7 * δ) := by
      have h1 : G ^ 7 ≤ (4 * Cb ^ 2 * (Mr : ℝ) ^ (1 - 2 * σ + δ)) ^ 7 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) hG_le 7
      rw [mul_pow, ← Real.rpow_natCast ((Mr : ℝ) ^ _), ← Real.rpow_mul hMr_pos.le] at h1
      calc G ^ 7 * (Mr : ℝ) ^ 4
          ≤ ((4 * Cb ^ 2) ^ 7 * (Mr : ℝ) ^ ((1 - 2 * σ + δ) * (7 : ℕ))) * (Mr : ℝ) ^ (4 : ℝ) := by
            rw [show (Mr : ℝ) ^ (4 : ℝ) = (Mr : ℝ) ^ 4 by norm_num]; gcongr
        _ = (4 * Cb ^ 2) ^ 7 * ((Mr : ℝ) ^ ((1 - 2 * σ + δ) * (7 : ℕ)) * (Mr : ℝ) ^ (4 : ℝ)) := by ring
        _ = (4 * Cb ^ 2) ^ 7 * (Mr : ℝ) ^ (11 - 14 * σ + 7 * δ) := by
            rw [← Real.rpow_add hMr_pos]; congr 2; push_cast; ring
    have hMr_neg : (Mr : ℝ) ^ (11 - 14 * σ + 7 * δ) ≤
        (2 : ℝ) ^ (7 * Kmax) * T ^ (LW * (11 - 14 * σ) + 7 * δ) := by
      rw [Real.rpow_add hMr_pos]
      have hpart1 : (Mr : ℝ) ^ (11 - 14 * σ) ≤ T ^ (LW * (11 - 14 * σ)) := by
        calc (Mr : ℝ) ^ (11 - 14 * σ) ≤ (T ^ LW) ^ (11 - 14 * σ) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hMr_lo (by linarith)
          _ = T ^ (LW * (11 - 14 * σ)) := by rw [← Real.rpow_mul hT_pos.le]
      have hpart2 : (Mr : ℝ) ^ (7 * δ) ≤ (2 : ℝ) ^ (7 * Kmax) * T ^ (7 * δ) := by
        calc (Mr : ℝ) ^ (7 * δ) ≤ ((2 : ℝ) ^ Kmax * T ^ U) ^ (7 * δ) :=
              Real.rpow_le_rpow hMr_pos.le hMr_hi (by positivity)
          _ = ((2 : ℝ) ^ Kmax) ^ (7 * δ) * (T ^ U) ^ (7 * δ) :=
              Real.mul_rpow (by positivity) (by positivity)
          _ ≤ ((2 : ℝ) ^ Kmax) ^ (7 : ℝ) * T ^ (7 * δ) := by
              rw [← Real.rpow_mul hT_pos.le]
              refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
              · exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num)) (by linarith)
              · exact Real.rpow_le_rpow_of_exponent_le (by linarith)
                  (by have := hbud.2.2.2.2.2.2.1; nlinarith)
          _ = (2 : ℝ) ^ (7 * Kmax) * T ^ (7 * δ) := by
              rw [show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_comm Kmax 7]
      calc (Mr : ℝ) ^ (11 - 14 * σ) * (Mr : ℝ) ^ (7 * δ)
          ≤ T ^ (LW * (11 - 14 * σ)) * ((2 : ℝ) ^ (7 * Kmax) * T ^ (7 * δ)) :=
            mul_le_mul hpart1 hpart2 (by positivity) (by positivity)
        _ = (2 : ℝ) ^ (7 * Kmax) * (T ^ (LW * (11 - 14 * σ)) * T ^ (7 * δ)) := by ring
        _ = (2 : ℝ) ^ (7 * Kmax) * T ^ (LW * (11 - 14 * σ) + 7 * δ) := by
            rw [← Real.rpow_add hT_pos]
    have hV14 : 1 / V ^ 14 ≤ ((Kmax : ℝ) ^ 14 * 12 ^ (14 * Kmax)) * (Real.log (4 * T)) ^ (14 * Kmax) := by
      have h14 := pow_le_pow_left₀ (by positivity) hinvV 14
      rw [one_div_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm Kmax 14] at h14
      exact h14
    have hlogTs : Real.log (Ts + 2) ≤ Real.log (4 * T) :=
      Real.log_le_log (by linarith) (by linarith)
    have hT_pow : T * T ^ (LW * (11 - 14 * σ) + 7 * δ) = T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ) := by
      calc T * T ^ (LW * (11 - 14 * σ) + 7 * δ)
          = T ^ (1 : ℝ) * T ^ (LW * (11 - 14 * σ) + 7 * δ) := by rw [Real.rpow_one]
        _ = T ^ (1 + LW * (11 - 14 * σ) + 7 * δ) := by rw [← Real.rpow_add hT_pos]; congr 1; ring
        _ = T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ) := by rw [hbud.2.2.2.2.2.2.2.2.2.2.1]
    have hTs_le : Ts * (Real.log (Ts + 2)) ^ 6 ≤ 2 * T * (Real.log (4 * T)) ^ 6 := by
      have hlog_nn : 0 ≤ Real.log (Ts + 2) := Real.log_nonneg (by linarith)
      exact mul_le_mul hTs (pow_le_pow_left₀ hlog_nn hlogTs 6) (pow_nonneg hlog_nn 6) (by linarith)
    calc Ts * (Real.log (Ts + 2)) ^ 6 * (G ^ 7 * (Mr : ℝ) ^ 4 / V ^ 14)
        = (Ts * (Real.log (Ts + 2)) ^ 6) * ((G ^ 7 * (Mr : ℝ) ^ 4) * (1 / V ^ 14)) := by ring
      _ ≤ (2 * T * (Real.log (4 * T)) ^ 6) *
            (((4 * Cb ^ 2) ^ 7 * ((2 : ℝ) ^ (7 * Kmax) * T ^ (LW * (11 - 14 * σ) + 7 * δ))) *
              (((Kmax : ℝ) ^ 14 * 12 ^ (14 * Kmax)) * (Real.log (4 * T)) ^ (14 * Kmax))) := by
          refine mul_le_mul hTs_le ?_ (by positivity) (by positivity)
          exact mul_le_mul (hG7.trans (mul_le_mul_of_nonneg_left hMr_neg (by positivity))) hV14
            (by positivity) (by positivity)
      _ = (2 * (4 * Cb ^ 2) ^ 7 * (2 : ℝ) ^ (7 * Kmax) * ((Kmax : ℝ) ^ 14 * 12 ^ (14 * Kmax))) *
            ((Real.log (4 * T)) ^ (14 * Kmax) * (Real.log (4 * T)) ^ 6) *
            (T * T ^ (LW * (11 - 14 * σ) + 7 * δ)) := by ring
      _ = _ := by rw [← pow_add, hT_pow]
  have hpiece_bd : ∀ (Ts : ℝ) (p : ℕ), 2 ≤ Ts → Ts ≤ 2 * T →
      ((Ur.filter (fun m => Ts ≤ γ m ∧ γ m ≤ 2 * Ts ∧ m % 2 = p)).card : ℝ) ≤
        CHW * (((4 * Cb ^ 2 * (2 : ℝ) ^ (2 * Kmax) * ((Kmax : ℝ) ^ 2 * 12 ^ (2 * Kmax))) +
          2 * (4 * Cb ^ 2) ^ 7 * (2 : ℝ) ^ (7 * Kmax) * ((Kmax : ℝ) ^ 14 * 12 ^ (14 * Kmax))) *
          (Real.log (4 * T)) ^ (14 * Kmax + 6) * T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ)) := by
    intro Ts p hTs2 hTs_hi
    set S := Ur.filter (fun m => Ts ≤ γ m ∧ γ m ≤ 2 * Ts ∧ m % 2 = p)
    have hsep_S : ∀ m1 ∈ S, ∀ m2 ∈ S, m1 ≠ m2 → 1 ≤ |γ m1 - γ m2| := by
      intro m1 hm1 m2 hm2 hne
      have h1 := Finset.mem_filter.mp hm1
      have h2 := Finset.mem_filter.mp hm2
      have hr1 := hγ_rng m1 h1.1
      have hr2 := hγ_rng m2 h2.1
      have hpar : m1 % 2 = m2 % 2 := h1.2.2.2.trans h2.2.2.2.symm
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hgap : m1 + 2 ≤ m2 := by omega
        have hgapR : (m1 : ℝ) + 2 ≤ (m2 : ℝ) := by exact_mod_cast hgap
        rw [abs_of_neg (by linarith)]; linarith
      · have hgap : m2 + 2 ≤ m1 := by omega
        have hgapR : (m2 : ℝ) + 2 ≤ (m1 : ℝ) := by exact_mod_cast hgap
        rw [abs_of_pos (by linarith)]; linarith
    have hinj : Set.InjOn γ (S : Set ℕ) := fun m1 hm1 m2 hm2 heq => by
      by_contra hne
      have := hsep_S m1 hm1 m2 hm2 hne
      rw [heq, sub_self, abs_zero] at this; linarith
    set W : Finset ℝ := S.image γ
    have hcard_eq : S.card = W.card := (Finset.card_image_of_injOn hinj).symm
    rw [hcard_eq]
    have hHW := hCHW Mr b Ts V W hMr1 hTs2 hV_pos
      (fun t ht => by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ht
        have := (Finset.mem_filter.mp hm).2
        exact ⟨this.1, this.2.1⟩)
      (fun t1 ht1 t2 ht2 hne => by
        obtain ⟨m1, hm1, rfl⟩ := Finset.mem_image.mp ht1
        obtain ⟨m2, hm2, rfl⟩ := Finset.mem_image.mp ht2
        exact hsep_S m1 hm1 m2 hm2 (fun h => hne (congrArg γ h)))
      (fun t ht => by
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp ht
        exact hγ_val m (Finset.mem_filter.mp hm).1)
    refine hHW.trans ?_
    have h2 := hterm2 Ts (by linarith) hTs_hi
    have hsum : G * (Mr : ℝ) / V ^ 2 + Ts * (Real.log (Ts + 2)) ^ 6 * (G ^ 7 * (Mr : ℝ) ^ 4 / V ^ 14) ≤
        ((4 * Cb ^ 2 * (2 : ℝ) ^ (2 * Kmax) * ((Kmax : ℝ) ^ 2 * 12 ^ (2 * Kmax))) +
          2 * (4 * Cb ^ 2) ^ 7 * (2 : ℝ) ^ (7 * Kmax) * ((Kmax : ℝ) ^ 14 * 12 ^ (14 * Kmax))) *
          (Real.log (4 * T)) ^ (14 * Kmax + 6) * T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ) := by
      linarith
    exact mul_le_mul_of_nonneg_left hsum hCHW_pos.le
  set S00 := Ur.filter (fun m => T / 2 ≤ γ m ∧ γ m ≤ 2 * (T / 2) ∧ m % 2 = 0)
  set S01 := Ur.filter (fun m => T / 2 ≤ γ m ∧ γ m ≤ 2 * (T / 2) ∧ m % 2 = 1)
  set S10 := Ur.filter (fun m => T ≤ γ m ∧ γ m ≤ 2 * T ∧ m % 2 = 0)
  set S11 := Ur.filter (fun m => T ≤ γ m ∧ γ m ≤ 2 * T ∧ m % 2 = 1)
  set S20 := Ur.filter (fun m => 2 * T ≤ γ m ∧ γ m ≤ 2 * (2 * T) ∧ m % 2 = 0)
  set S21 := Ur.filter (fun m => 2 * T ≤ γ m ∧ γ m ≤ 2 * (2 * T) ∧ m % 2 = 1)
  have hcov6 : Ur ⊆ ((S00 ∪ S01) ∪ (S10 ∪ S11)) ∪ (S20 ∪ S21) := by
    intro m hm
    have hrng := hγ_rng m hm
    have hmod : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
    simp only [S00, S01, S10, S11, S20, S21, Finset.mem_union, Finset.mem_filter]
    by_cases h1 : γ m ≤ T
    · rcases hmod with h0 | h0
      · left; left; left; exact ⟨hm, hrng.2.2.1, by linarith, h0⟩
      · left; left; right; exact ⟨hm, hrng.2.2.1, by linarith, h0⟩
    · by_cases h2 : γ m ≤ 2 * T
      · rcases hmod with h0 | h0
        · left; right; left; exact ⟨hm, by linarith, h2, h0⟩
        · left; right; right; exact ⟨hm, by linarith, h2, h0⟩
      · rcases hmod with h0 | h0
        · right; left; exact ⟨hm, by linarith, by linarith [hrng.2.2.2], h0⟩
        · right; right; exact ⟨hm, by linarith, by linarith [hrng.2.2.2], h0⟩
  have hcard6 : (Ur.card : ℝ) ≤
      (S00.card : ℝ) + (S01.card : ℝ) + (S10.card : ℝ) +
        (S11.card : ℝ) + (S20.card : ℝ) + (S21.card : ℝ) := by
    have hnat : Ur.card ≤ S00.card + S01.card + S10.card + S11.card + S20.card + S21.card := by
      calc Ur.card ≤ (((S00 ∪ S01) ∪ (S10 ∪ S11)) ∪ (S20 ∪ S21)).card := Finset.card_le_card hcov6
        _ ≤ ((S00 ∪ S01) ∪ (S10 ∪ S11)).card + (S20 ∪ S21).card := Finset.card_union_le _ _
        _ ≤ (S00 ∪ S01).card + (S10 ∪ S11).card + (S20.card + S21.card) :=
            Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)
        _ ≤ (S00.card + S01.card) + (S10.card + S11.card) + (S20.card + S21.card) :=
            Nat.add_le_add_right (Nat.add_le_add (Finset.card_union_le _ _) (Finset.card_union_le _ _)) _
        _ = _ := by omega
    exact_mod_cast hnat
  have b00 := hpiece_bd (T / 2) 0 (by linarith) (by linarith)
  have b01 := hpiece_bd (T / 2) 1 (by linarith) (by linarith)
  have b10 := hpiece_bd T 0 (by linarith) (by linarith)
  have b11 := hpiece_bd T 1 (by linarith) (by linarith)
  have b20 := hpiece_bd (2 * T) 0 (by linarith) le_rfl
  have b21 := hpiece_bd (2 * T) 1 (by linarith) le_rfl
  linarith

lemma single_block_shifted_bin_bound {CHW : ℝ} (hCHW_pos : 0 < CHW)
    (hCHW : ∀ (M : ℕ) (a : ℕ → ℂ) (T V : ℝ) (W : Finset ℝ),
      1 ≤ M → 2 ≤ T → 0 < V →
      (∀ t ∈ W, T ≤ t ∧ t ≤ 2 * T) →
      (∀ t1 ∈ W, ∀ t2 ∈ W, t1 ≠ t2 → 1 ≤ |t1 - t2|) →
      (∀ t ∈ W, V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖) →
      let G := ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2
      (W.card : ℝ) ≤
        CHW * (G * (M : ℝ) / V ^ 2 +
          T * (Real.log (T + 2)) ^ 6 * (G ^ 7 * (M : ℝ) ^ 4 / V ^ 14)))
    {δ C3 Cd : ℝ} (hδ0 : 0 < δ) (hδ_hi : δ ≤ 1 / 5000) (hC3 : 0 < C3) (hCd : 1 ≤ Cd)
    {Kmax : ℕ} (hKmax_ge : 2 / δ ≤ (Kmax : ℝ)) (hKmax_pos : 1 ≤ Kmax)
    (hdiv : ∀ m : ℕ, 1 ≤ m → (ArithmeticFunction.sigma 0 m : ℝ) ≤ Cd * (m : ℝ) ^ (δ / (2 * (Kmax : ℝ))))
    {σ T : ℝ} (hσ1 : 9 / 10 < σ) (hσ2 : σ ≤ 1) (hT : 100 ≤ T)
    {N : ℕ} (hN2 : 2 ≤ N)
    (hN_lo : T ^ (δ / 2) ≤ (N : ℝ))
    (hN_hi : (N : ℝ) ≤ T ^ (3 / (2 * (3 * σ - 1)) / 2))
    (c' : ℕ → ℂ) (hc' : ∀ n : ℕ, 1 ≤ n → ‖c' n‖ ≤ C3 * (ArithmeticFunction.sigma 0 n : ℝ))
    (Ubin : Finset ℕ) (γ : ℕ → ℝ)
    (hγ_rng : ∀ m ∈ Ubin, (m : ℝ) ≤ γ m ∧ γ m ≤ (m : ℝ) + 1 ∧ T / 2 ≤ γ m ∧ γ m ≤ 3 * T)
    (hγ_val : ∀ m ∈ Ubin,
      1 / (12 * Real.log T) ≤
        ‖∑ n ∈ Finset.Ioc N (2 * N), c' n * (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (γ m : ℂ)))‖) :
    let Cb : ℝ := (max 1 (C3 * Cd * Cd)) ^ Kmax
    let Cterm : ℝ := 6 * (Kmax : ℝ) * CHW *
      ((4 * Cb ^ 2 * (2 : ℝ) ^ (2 * Kmax) * ((Kmax : ℝ) ^ 2 * 12 ^ (2 * Kmax))) +
        2 * (4 * Cb ^ 2) ^ 7 * (2 : ℝ) ^ (7 * Kmax) * ((Kmax : ℝ) ^ 14 * 12 ^ (14 * Kmax)))
    (Ubin.card : ℝ) ≤
      Cterm * (Real.log (4 * T)) ^ (14 * Kmax + 6) *
        T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ) := by
  intro Cb Cterm
  have hT_pos : 0 < T := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hbud := exponent_budget_9_10 hσ1 hσ2 hδ0 hδ_hi
  have h3σ : 0 < 3 * σ - 1 := hbud.1
  set U : ℝ := 3 / (2 * (3 * σ - 1))
  set LW : ℝ := (6 * σ - 4) / ((14 * σ - 11) * (3 * σ - 1))
  have hU_pos : 0 < U := by dsimp [U]; positivity
  set k : ℕ := ⌊U * Real.log T / Real.log (N : ℝ)⌋₊
  have hlogN_hi : Real.log (N : ℝ) ≤ (U / 2) * Real.log T := by
    have h := Real.log_le_log hN_pos hN_hi
    rwa [Real.log_rpow hT_pos] at h
  have hlogN_lo : (δ / 2) * Real.log T ≤ Real.log (N : ℝ) := by
    have h := Real.log_le_log (by positivity) hN_lo
    rwa [Real.log_rpow hT_pos] at h
  have hk_ge2 : 2 ≤ k := by
    apply Nat.le_floor
    rw [le_div_iff₀ hlogN_pos]; push_cast; linarith
  have hk_le_Kmax : k ≤ Kmax := by
    have hle : (k : ℝ) ≤ (Kmax : ℝ) := by
      calc (k : ℝ) ≤ U * Real.log T / Real.log (N : ℝ) := Nat.floor_le (by positivity)
        _ ≤ 1 * Real.log T / ((δ / 2) * Real.log T) :=
            div_le_div₀ (by positivity) (by nlinarith [hbud.2.2.2.2.2.2.1]) (by positivity) hlogN_lo
        _ = 2 / δ := by field_simp [hlogT_pos.ne', hδ0.ne']
        _ ≤ (Kmax : ℝ) := hKmax_ge
    exact_mod_cast hle
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk_hi : ((N ^ k : ℕ) : ℝ) ≤ T ^ U := by
    have hlog : Real.log ((N ^ k : ℕ) : ℝ) ≤ Real.log (T ^ U) := by
      rw [Nat.cast_pow, Real.log_pow, Real.log_rpow hT_pos]
      have hfl := (le_div_iff₀ hlogN_pos).mp (Nat.floor_le (by positivity) : (k : ℝ) ≤ U * Real.log T / Real.log (N : ℝ))
      linarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
  have hNk_lo : T ^ LW ≤ ((N ^ k : ℕ) : ℝ) := by
    have hlog : Real.log (T ^ LW) ≤ Real.log ((N ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Real.log_pow, Real.log_rpow hT_pos]
      have hlt := Nat.lt_floor_add_one (U * Real.log T / Real.log (N : ℝ))
      have hmul : U * Real.log T ≤ ((k : ℝ) + 1) * Real.log (N : ℝ) := by
        have := (div_lt_iff₀ hlogN_pos).mp hlt; dsimp [k] at this ⊢; linarith
      have hk23 : (2 / 3 : ℝ) * ((k : ℝ) + 1) ≤ (k : ℝ) := by
        have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge2
        linarith
      have h1 : LW * Real.log T ≤ (2 / 3) * U * Real.log T := by
        have := hbud.2.2.2.2.2.1; nlinarith
      nlinarith
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog
  set aσ : ℕ → ℂ := fun n => c' n * (((n : ℝ) ^ (-σ) : ℝ) : ℂ)
  set b : ℕ → ℂ := powCoeff N aσ k
  have haσ_bd : ∀ n : ℕ, 1 ≤ n → ‖aσ n‖ ≤ (C3 * Cd) * (n : ℝ) ^ (-σ + δ / (2 * (Kmax : ℝ))) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    dsimp [aσ]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hn_pos _),
      Real.rpow_add hn_pos]
    have h1 := hc' n hn
    have h2 := hdiv n hn
    calc ‖c' n‖ * (n : ℝ) ^ (-σ)
        ≤ (C3 * (ArithmeticFunction.sigma 0 n : ℝ)) * (n : ℝ) ^ (-σ) := by gcongr
      _ ≤ (C3 * (Cd * (n : ℝ) ^ (δ / (2 * (Kmax : ℝ))))) * (n : ℝ) ^ (-σ) := by gcongr
      _ = (C3 * Cd) * ((n : ℝ) ^ (-σ) * (n : ℝ) ^ (δ / (2 * (Kmax : ℝ)))) := by ring
  have hb_bd : ∀ m : ℕ, 1 ≤ m → ‖b m‖ ≤ Cb * (m : ℝ) ^ (-σ + δ / 2) := by
    intro m hm
    have h := norm_powCoeff_le N aσ σ (δ / (2 * (Kmax : ℝ))) (C3 * Cd) Cd
      (by positivity) hCd (by positivity) haσ_bd hdiv k (by omega) m hm
    have hC_le : (C3 * Cd) ^ k * Cd ^ k ≤ Cb := by
      dsimp [Cb]
      rw [← mul_pow]
      calc (C3 * Cd * Cd) ^ k ≤ (max 1 (C3 * Cd * Cd)) ^ k :=
            pow_le_pow_left₀ (by positivity) (le_max_right _ _) k
        _ ≤ (max 1 (C3 * Cd * Cd)) ^ Kmax := pow_le_pow_right₀ (le_max_left _ _) hk_le_Kmax
    have hexp_le : (k : ℝ) * (δ / (2 * (Kmax : ℝ))) ≤ δ / 2 := by
      have hk_le : (k : ℝ) ≤ (Kmax : ℝ) := by exact_mod_cast hk_le_Kmax
      have hKm_pos : (0 : ℝ) < (Kmax : ℝ) := Nat.cast_pos.mpr hKmax_pos
      calc (k : ℝ) * (δ / (2 * (Kmax : ℝ)))
          ≤ (Kmax : ℝ) * (δ / (2 * (Kmax : ℝ))) := by gcongr
        _ = δ / 2 := by field_simp [hKm_pos.ne']
    have hrpow_le : (m : ℝ) ^ (-σ + (k : ℝ) * (δ / (2 * (Kmax : ℝ)))) ≤ (m : ℝ) ^ (-σ + δ / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hm) (by linarith)
    exact h.trans (mul_le_mul hC_le hrpow_le (by positivity) (by positivity))
  set V : ℝ := 1 / ((k : ℝ) * (12 * Real.log T) ^ k)
  have hV_pos : 0 < V := by dsimp [V]; positivity
  have hlog_ge1 : (1 : ℝ) ≤ Real.log (4 * T) := by
    have h1 : Real.exp 1 ≤ 4 * T := by linarith [Real.exp_one_lt_d9]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hinvV : 1 / V ≤ (Kmax : ℝ) * 12 ^ Kmax * (Real.log (4 * T)) ^ Kmax := by
    dsimp [V]; rw [one_div_one_div]
    have hkR : (k : ℝ) ≤ (Kmax : ℝ) := by exact_mod_cast hk_le_Kmax
    have hlog_le : Real.log T ≤ Real.log (4 * T) := Real.log_le_log hT_pos (by linarith)
    have h12 : (12 * Real.log T) ^ k ≤ 12 ^ Kmax * (Real.log (4 * T)) ^ Kmax := by
      rw [← mul_pow]
      calc (12 * Real.log T) ^ k ≤ (12 * Real.log (4 * T)) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith) k
        _ ≤ (12 * Real.log (4 * T)) ^ Kmax :=
            pow_le_pow_right₀ (by linarith) hk_le_Kmax
    calc (k : ℝ) * (12 * Real.log T) ^ k
        ≤ (Kmax : ℝ) * (12 ^ Kmax * (Real.log (4 * T)) ^ Kmax) :=
          mul_le_mul hkR h12 (by positivity) (by positivity)
      _ = _ := by ring
  have hcover_r : Ubin ⊆ (Finset.range k).biUnion (fun r =>
      Ubin.filter (fun m =>
        V ≤ ‖∑ q ∈ Finset.Ioc (2 ^ r * N ^ k) (2 * (2 ^ r * N ^ k)),
          b q * (q : ℂ) ^ (-(Complex.I * (γ m : ℂ)))‖)) := by
    intro m hm
    rw [Finset.mem_biUnion]
    have hval := hγ_val m hm
    have hrew : ∑ n ∈ Finset.Ioc N (2 * N), c' n * (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (γ m : ℂ))) =
        ∑ n ∈ Finset.Ioc N (2 * N), aσ n * (n : ℂ) ^ (-(Complex.I * (γ m : ℂ))) := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := by simp only [Finset.mem_Ioc] at hn; omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
      dsimp [aσ]
      rw [show -((σ : ℂ) + Complex.I * (γ m : ℂ)) = ((-σ : ℝ) : ℂ) + -(Complex.I * (γ m : ℂ)) by
        push_cast; ring, Complex.cpow_add _ _ hn_ne, ← Complex.ofReal_natCast,
        ← Complex.ofReal_cpow hn_pos.le]
      ring
    rw [hrew] at hval
    have hpow_ge : (1 / (12 * Real.log T)) ^ k ≤
        ‖∑ q ∈ Finset.Ioc (N ^ k) ((2 * N) ^ k), b q * (q : ℂ) ^ (-(Complex.I * (γ m : ℂ)))‖ := by
      rw [← dirichlet_pow_eq N (by omega) aσ (Complex.I * (γ m : ℂ)) k (by omega), norm_pow]
      exact pow_le_pow_left₀ (by positivity) hval k
    rw [sum_Ioc_dyadic_pow N k (by omega), Finset.sum_biUnion (disjoint_Ioc_dyadic_pow N k)] at hpow_ge
    have htri := hpow_ge.trans (norm_sum_le _ _)
    by_contra hno
    push Not at hno
    have hlt : ∑ r ∈ Finset.range k,
        ‖∑ q ∈ Finset.Ioc (2 ^ r * N ^ k) (2 * (2 ^ r * N ^ k)),
          b q * (q : ℂ) ^ (-(Complex.I * (γ m : ℂ)))‖ <
        ∑ _r ∈ Finset.range k, V := by
      refine Finset.sum_lt_sum (fun r hr => ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
      · have hnot := hno r hr
        rw [Finset.mem_filter] at hnot
        exact le_of_not_ge (fun h => hnot ⟨hm, h⟩)
      · have hnot := hno 0 (Finset.mem_range.mpr (by omega))
        rw [Finset.mem_filter] at hnot
        exact lt_of_not_ge (fun h => hnot ⟨hm, h⟩)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    have hkv : (k : ℝ) * V = (1 / (12 * Real.log T)) ^ k := by
      dsimp [V]; rw [one_div_pow]; field_simp [hk_pos.ne']
    linarith
  have hr_bd : ∀ r ∈ Finset.range k,
      ((Ubin.filter (fun m =>
        V ≤ ‖∑ q ∈ Finset.Ioc (2 ^ r * N ^ k) (2 * (2 ^ r * N ^ k)),
          b q * (q : ℂ) ^ (-(Complex.I * (γ m : ℂ)))‖)).card : ℝ) ≤
      (6 * CHW *
        ((4 * Cb ^ 2 * (2 : ℝ) ^ (2 * Kmax) * ((Kmax : ℝ) ^ 2 * 12 ^ (2 * Kmax))) +
          2 * (4 * Cb ^ 2) ^ 7 * (2 : ℝ) ^ (7 * Kmax) * ((Kmax : ℝ) ^ 14 * 12 ^ (14 * Kmax)))) *
        (Real.log (4 * T)) ^ (14 * Kmax + 6) *
        T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ) := by
    intro r hr
    rw [Finset.mem_range] at hr
    set Mr : ℕ := 2 ^ r * N ^ k
    have hMr1 : 1 ≤ Mr := Nat.mul_pos (pow_pos (by norm_num) r) (pow_pos (by omega) k)
    have hMr_lo : T ^ LW ≤ (Mr : ℝ) :=
      hNk_lo.trans (by exact_mod_cast Nat.le_mul_of_pos_left (N ^ k) (pow_pos (by norm_num) r))
    have hMr_hi : (Mr : ℝ) ≤ (2 : ℝ) ^ Kmax * T ^ U := by
      have h2r : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ Kmax := pow_le_pow_right₀ (by norm_num) (by omega)
      calc (Mr : ℝ) = (2 : ℝ) ^ r * ((N ^ k : ℕ) : ℝ) := by dsimp [Mr]; push_cast; rfl
        _ ≤ (2 : ℝ) ^ Kmax * T ^ U := mul_le_mul h2r hNk_hi (by positivity) (by positivity)
    exact single_block_pow_dyadic_bound hCHW_pos hCHW hδ0 hδ_hi (by dsimp [Cb]; positivity) hMr1
      hσ1 hσ2 hT hV_pos hMr_lo hMr_hi hinvV b hb_bd _ γ
      (fun m hm => hγ_rng m (Finset.mem_filter.mp hm).1)
      (fun m hm => (Finset.mem_filter.mp hm).2)
  have hcard_tot : Ubin.card ≤ ∑ r ∈ Finset.range k,
      (Ubin.filter (fun m =>
        V ≤ ‖∑ q ∈ Finset.Ioc (2 ^ r * N ^ k) (2 * (2 ^ r * N ^ k)),
          b q * (q : ℂ) ^ (-(Complex.I * (γ m : ℂ)))‖)).card :=
    (Finset.card_le_card hcover_r).trans Finset.card_biUnion_le
  calc (Ubin.card : ℝ)
      ≤ ∑ r ∈ Finset.range k,
          ((Ubin.filter (fun m =>
            V ≤ ‖∑ q ∈ Finset.Ioc (2 ^ r * N ^ k) (2 * (2 ^ r * N ^ k)),
              b q * (q : ℂ) ^ (-(Complex.I * (γ m : ℂ)))‖)).card : ℝ) := by
        exact_mod_cast hcard_tot
    _ ≤ ∑ _r ∈ Finset.range k,
          ((6 * CHW *
            ((4 * Cb ^ 2 * (2 : ℝ) ^ (2 * Kmax) * ((Kmax : ℝ) ^ 2 * 12 ^ (2 * Kmax))) +
              2 * (4 * Cb ^ 2) ^ 7 * (2 : ℝ) ^ (7 * Kmax) * ((Kmax : ℝ) ^ 14 * 12 ^ (14 * Kmax)))) *
            (Real.log (4 * T)) ^ (14 * Kmax + 6) *
            T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ)) :=
        Finset.sum_le_sum hr_bd
    _ = (k : ℝ) * ((6 * CHW *
          ((4 * Cb ^ 2 * (2 : ℝ) ^ (2 * Kmax) * ((Kmax : ℝ) ^ 2 * 12 ^ (2 * Kmax))) +
            2 * (4 * Cb ^ 2) ^ 7 * (2 : ℝ) ^ (7 * Kmax) * ((Kmax : ℝ) ^ 14 * 12 ^ (14 * Kmax)))) *
          (Real.log (4 * T)) ^ (14 * Kmax + 6) *
          T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ Cterm * (Real.log (4 * T)) ^ (14 * Kmax + 6) *
          T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ) := by
        have hkR : (k : ℝ) ≤ (Kmax : ℝ) := by exact_mod_cast hk_le_Kmax
        have hpos : 0 ≤ (6 * CHW *
          ((4 * Cb ^ 2 * (2 : ℝ) ^ (2 * Kmax) * ((Kmax : ℝ) ^ 2 * 12 ^ (2 * Kmax))) +
            2 * (4 * Cb ^ 2) ^ 7 * (2 : ℝ) ^ (7 * Kmax) * ((Kmax : ℝ) ^ 14 * 12 ^ (14 * Kmax)))) *
          (Real.log (4 * T)) ^ (14 * Kmax + 6) *
          T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ) := by
          have hlog_nn : 0 ≤ Real.log (4 * T) := Real.log_nonneg (by linarith)
          positivity
        have hmul := mul_le_mul_of_nonneg_right hkR hpos
        refine hmul.trans_eq ?_
        dsimp [Cterm]; ring

/- ### 5. Type II Elimination & Band Estimate on 9/10 < σ ≤ 1 -/

lemma typeII_integral_le_half {C3 CW δ σ T : ℝ} (hC3_pos : 0 < C3) (hCW_pos : 0 < CW)
    (hCW : ∀ t : ℝ, ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ ≤
      CW * (|t| + 2) ^ (1 / 6 : ℝ) * Real.log (|t| + 2))
    (hδ0 : 0 < δ) (hδ_hi : δ ≤ 1 / 5000) (hσ1 : 9 / 10 < σ) (hσ2 : σ ≤ 1)
    (hT100 : 100 ≤ T)
    (hX_ge16 : 16 ≤ T ^ δ)
    (hTII_bd : 40 * C3 * CW * (Real.log (4 * T)) ^ 2 ≤ T ^ ((3 / 10) * δ))
    {ρ : ℂ} (hρ1 : σ ≤ ρ.re) (hγ1 : T < ρ.im) (hγ2 : ρ.im ≤ 2 * T) :
    let X : ℝ := T ^ δ
    let Y : ℝ := T ^ (1 / (6 * σ - 3) + 2 * δ)
    C3 * Y ^ (1 / 2 - ρ.re) *
      ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
        ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) *
          ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * (t : ℂ)))‖ ≤ 1 / 2 := by
  intro X Y
  have hT_pos : 0 < T := by linarith
  have hbud := exponent_budget_9_10 hσ1 hσ2 hδ0 hδ_hi
  have hlog4T_nn : 0 ≤ Real.log (4 * T) := Real.log_nonneg (by linarith)
  have hMX_bd : ∀ t : ℝ,
      ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * (t : ℂ)))‖ ≤
      3 * T ^ (δ / 2) := by
    intro t
    have htri : ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * (t : ℂ)))‖ ≤
        ∑ n ∈ Finset.Ico 1 (⌊X⌋₊ + 1), (1 / Real.sqrt (n : ℝ)) := by
      rw [show Finset.Icc 1 ⌊X⌋₊ = Finset.Ico 1 (⌊X⌋₊ + 1) by ext x; simp]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      rw [norm_mul, Complex.norm_intCast, Complex.norm_natCast_cpow_of_pos hn1]
      have hre : (-(1 / 2 + Complex.I * (t : ℂ))).re = -(1 / 2) := by simp
      rw [hre, Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, ← one_div]
      have hmoeb : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
      exact mul_le_of_le_one_left (by positivity) hmoeb
    refine htri.trans ((WeylSubconvexity.sum_inv_sqrt_le (⌊X⌋₊ + 1)).trans ?_)
    have hfl : ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ 2 * X := by
      push_cast; linarith [Nat.floor_le (by linarith : 0 ≤ X)]
    have hsq : Real.sqrt ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ (3 / 2) * T ^ (δ / 2) := by
      calc Real.sqrt ((⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ Real.sqrt (2 * X) := Real.sqrt_le_sqrt hfl
        _ = Real.sqrt 2 * Real.sqrt (T ^ δ) := Real.sqrt_mul (by norm_num) _
        _ ≤ (3 / 2) * T ^ (δ / 2) := by
            have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
            have hsqT : Real.sqrt (T ^ δ) = T ^ (δ / 2) := by
              rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT_pos.le]; congr 1; ring
            rw [hsqT]; gcongr
    linarith
  have hlogγ_pos : 0 < Real.log ρ.im := Real.log_pos (by linarith)
  have hlogγ_le : Real.log ρ.im ≤ Real.log (4 * T) := Real.log_le_log (by linarith) (by linarith)
  have hint_bd : ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
      ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) *
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * (t : ℂ)))‖ ≤
      12 * CW * (4 * T) ^ (1 / 6 : ℝ) * (Real.log (4 * T)) ^ 2 * T ^ (δ / 2) := by
    have hle : ∀ t ∈ Set.uIoc (ρ.im - Real.log ρ.im) (ρ.im + Real.log ρ.im),
        ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) *
          ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * (t : ℂ)))‖ ≤
        CW * (4 * T) ^ (1 / 6 : ℝ) * Real.log (4 * T) * (3 * T ^ (δ / 2)) := by
      intro t ht
      rw [Set.uIoc_of_le (by linarith)] at ht
      rw [norm_mul]
      have hlog_le_T : Real.log ρ.im ≤ T := by
        have h1 : Real.log ρ.im ≤ Real.log (2 * T) := Real.log_le_log (by linarith) hγ2
        have h3 : Real.log (2 * T) = Real.log 2 + Real.log T := Real.log_mul (by norm_num) hT_pos.ne'
        have h4 := Real.log_le_sub_one_of_pos hT_pos
        linarith [Real.log_two_lt_d9]
      have ht_abs : |t| + 2 ≤ 4 * T := by
        have h1 : -(4 * T - 2) ≤ t := by linarith [ht.1]
        have h2 : t ≤ 4 * T - 2 := by linarith [ht.2]
        have := abs_le.mpr ⟨h1, h2⟩; linarith
      have hz_bd : ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ))‖ ≤
          CW * (4 * T) ^ (1 / 6 : ℝ) * Real.log (4 * T) := by
        refine (hCW t).trans ?_
        have h1 : (|t| + 2) ^ (1 / 6 : ℝ) ≤ (4 * T) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow (by positivity) ht_abs (by norm_num)
        have h2 : Real.log (|t| + 2) ≤ Real.log (4 * T) :=
          Real.log_le_log (by positivity) ht_abs
        have hlog_nn : 0 ≤ Real.log (|t| + 2) := Real.log_nonneg (by linarith [abs_nonneg t])
        gcongr
      exact mul_le_mul hz_bd (hMX_bd t) (norm_nonneg _) (by positivity)
    have hnorm_int := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) *
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * (t : ℂ)))‖)
      (a := ρ.im - Real.log ρ.im)
      (b := ρ.im + Real.log ρ.im)
      (C := CW * (4 * T) ^ (1 / 6 : ℝ) * Real.log (4 * T) * (3 * T ^ (δ / 2)))
      (fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
        exact hle t ht)
    have hnn : 0 ≤ ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
        ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) *
          ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
            ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * (t : ℂ)))‖ :=
      intervalIntegral.integral_nonneg (by linarith) (fun _ _ => norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn] at hnorm_int
    have hlen : |(ρ.im + Real.log ρ.im) - (ρ.im - Real.log ρ.im)| ≤ 2 * Real.log (4 * T) := by
      rw [show (ρ.im + Real.log ρ.im) - (ρ.im - Real.log ρ.im) = 2 * Real.log ρ.im by ring,
        abs_of_pos (by linarith)]
      linarith
    calc _ ≤ (CW * (4 * T) ^ (1 / 6 : ℝ) * Real.log (4 * T) * (3 * T ^ (δ / 2))) *
          |(ρ.im + Real.log ρ.im) - (ρ.im - Real.log ρ.im)| := hnorm_int
      _ ≤ (CW * (4 * T) ^ (1 / 6 : ℝ) * Real.log (4 * T) * (3 * T ^ (δ / 2))) *
          (2 * Real.log (4 * T)) :=
          mul_le_mul_of_nonneg_left hlen (by positivity)
      _ ≤ 12 * CW * (4 * T) ^ (1 / 6 : ℝ) * (Real.log (4 * T)) ^ 2 * T ^ (δ / 2) := by
          have : 0 ≤ CW * (4 * T) ^ (1 / 6 : ℝ) * (Real.log (4 * T)) ^ 2 * T ^ (δ / 2) := by positivity
          linarith [show (CW * (4 * T) ^ (1 / 6 : ℝ) * Real.log (4 * T) * (3 * T ^ (δ / 2))) *
            (2 * Real.log (4 * T)) = 6 * CW * (4 * T) ^ (1 / 6 : ℝ) * (Real.log (4 * T)) ^ 2 * T ^ (δ / 2) by ring]
  have hY_neg : Y ^ (1 / 2 - ρ.re) ≤ T ^ (-(1 / 6 : ℝ) - 2 * δ * (σ - 1 / 2)) := by
    have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (by linarith [hbud.2.2.2.2.2.2.2.2.1])
    calc Y ^ (1 / 2 - ρ.re) ≤ Y ^ (1 / 2 - σ) :=
          Real.rpow_le_rpow_of_exponent_le hY1 (by linarith)
      _ = T ^ ((1 / (6 * σ - 3) + 2 * δ) * (1 / 2 - σ)) := by dsimp [Y]; rw [← Real.rpow_mul hT_pos.le]
      _ = T ^ (-(1 / 6 : ℝ) - 2 * δ * (σ - 1 / 2)) := by
          congr 1; linarith [hbud.2.2.2.2.2.2.2.2.2.2.2.2.2]
  have h416 : (4 : ℝ) ^ (1 / 6 : ℝ) ≤ 3 / 2 := by
    have h1 : (4 : ℝ) ≤ (3 / 2 : ℝ) ^ (6 : ℕ) := by norm_num
    calc (4 : ℝ) ^ (1 / 6 : ℝ) ≤ ((3 / 2 : ℝ) ^ (6 : ℕ)) ^ (1 / 6 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
      _ = 3 / 2 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h4T : (4 * T) ^ (1 / 6 : ℝ) ≤ (3 / 2) * T ^ (1 / 6 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) hT_pos.le]; gcongr
  have hint2 : ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
      ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) *
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * (t : ℂ)))‖ ≤
      12 * CW * ((3 / 2) * T ^ (1 / 6 : ℝ)) * (Real.log (4 * T)) ^ 2 * T ^ (δ / 2) :=
    hint_bd.trans (by gcongr)
  have hnn_int : 0 ≤ ∫ t in (ρ.im - Real.log ρ.im)..(ρ.im + Real.log ρ.im),
      ‖riemannZeta (1 / 2 + Complex.I * (t : ℂ)) *
        ∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
          ((ArithmeticFunction.moebius n : ℤ) : ℂ) * (n : ℂ) ^ (-(1 / 2 + Complex.I * (t : ℂ)))‖ :=
    intervalIntegral.integral_nonneg (by linarith) (fun _ _ => norm_nonneg _)
  have h1 := mul_le_mul (mul_le_mul_of_nonneg_left hY_neg hC3_pos.le) hint2 hnn_int (by positivity)
  refine h1.trans ?_
  have hpow_simp : T ^ (-(1 / 6 : ℝ) - 2 * δ * (σ - 1 / 2)) * T ^ (1 / 6 : ℝ) * T ^ (δ / 2) =
      T ^ (-(δ * (2 * σ - 3 / 2))) := by
    rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; congr 1; ring
  have hpow_le : T ^ (-(δ * (2 * σ - 3 / 2))) ≤ T ^ (-((3 / 10) * δ)) := by
    refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
    have := hbud.2.2.2.2.2.2.2.2.2.2.2.2.1; nlinarith
  have hrew : C3 * T ^ (-(1 / 6 : ℝ) - 2 * δ * (σ - 1 / 2)) *
      (12 * CW * ((3 / 2) * T ^ (1 / 6 : ℝ)) * (Real.log (4 * T)) ^ 2 * T ^ (δ / 2)) =
      18 * C3 * CW * (Real.log (4 * T)) ^ 2 * T ^ (-(δ * (2 * σ - 3 / 2))) := by
    rw [← hpow_simp]; ring
  rw [hrew]
  calc 18 * C3 * CW * (Real.log (4 * T)) ^ 2 * T ^ (-(δ * (2 * σ - 3 / 2)))
      ≤ 20 * C3 * CW * (Real.log (4 * T)) ^ 2 * T ^ (-((3 / 10) * δ)) := by
        refine mul_le_mul ?_ hpow_le (by positivity) (by positivity)
        have : 0 ≤ C3 * CW * (Real.log (4 * T)) ^ 2 := by positivity
        linarith
    _ = (1 / 2) * ((40 * C3 * CW * (Real.log (4 * T)) ^ 2) / T ^ ((3 / 10) * δ)) := by
        rw [Real.rpow_neg hT_pos.le]; ring
    _ ≤ (1 / 2) * 1 := by
        gcongr; exact (div_le_one (by positivity)).mpr hTII_bd
    _ = 1 / 2 := by ring

lemma single_dyadic_box_bound
    {CHW : ℝ} (hCHW_pos : 0 < CHW)
    (hCHW : ∀ (M : ℕ) (a : ℕ → ℂ) (T V : ℝ) (W : Finset ℝ),
      1 ≤ M → 2 ≤ T → 0 < V →
      (∀ t ∈ W, T ≤ t ∧ t ≤ 2 * T) →
      (∀ t1 ∈ W, ∀ t2 ∈ W, t1 ≠ t2 → 1 ≤ |t1 - t2|) →
      (∀ t ∈ W, V ≤ ‖∑ n ∈ Finset.Ioc M (2 * M), a n * (n : ℂ) ^ (-(Complex.I * (t : ℂ)))‖) →
      let G := ∑ n ∈ Finset.Ioc M (2 * M), ‖a n‖ ^ 2
      (W.card : ℝ) ≤
        CHW * (G * (M : ℝ) / V ^ 2 +
          T * (Real.log (T + 2)) ^ 6 * (G ^ 7 * (M : ℝ) ^ 4 / V ^ 14)))
    {δ C3 Cd : ℝ} (hδ0 : 0 < δ) (hδ_hi : δ ≤ 1 / 5000) (hC3_pos : 0 < C3) (hCd_ge1 : 1 ≤ Cd)
    {Kmax kβ : ℕ} (hKmax_ge : 2 / δ ≤ (Kmax : ℝ)) (hKmax_pos : 1 ≤ Kmax)
    (hkβ_ge : 10 / δ ≤ (kβ : ℝ))
    {Hβ : ℝ} (hHβ_pos : 0 < Hβ) (hHkβ : (3 / 4 : ℝ) < (Hβ / (Hβ + 1)) ^ kβ)
    (hdiv : ∀ m : ℕ, 1 ≤ m → (ArithmeticFunction.sigma 0 m : ℝ) ≤ Cd * (m : ℝ) ^ (δ / (2 * (Kmax : ℝ))))
    {σ T : ℝ} (hσ1 : 9 / 10 < σ) (hσ2 : σ ≤ 1) (hT100 : 100 ≤ T)
    (hTβ_bd : 32 * C3 * Hβ ^ kβ * Real.log (4 * T) ≤ T ^ (8 : ℝ))
    (hTsh_bd : 4 ≤ T ^ (1 - δ))
    {N : ℕ} (hN_ge2 : 2 ≤ N) (hN_lo : T ^ (δ / 2) ≤ (N : ℝ))
    (hN_hi : (N : ℝ) ≤ T ^ (3 / (2 * (3 * σ - 1)) / 2))
    (c' : ℕ → ℂ) (hc'_bd : ∀ n : ℕ, 1 ≤ n → ‖c' n‖ ≤ C3 * (ArithmeticFunction.sigma 0 n : ℝ))
    (Kj : Finset ℕ)
    (hKj_ex : ∀ k ∈ Kj, ∃ ρ : ℂ,
      σ ≤ ρ.re ∧ ρ.re ≤ 1 ∧ T < ρ.im ∧ ρ.im ≤ 2 * T ∧
      (k : ℝ) < ρ.im ∧ ρ.im ≤ (k : ℝ) + 1 ∧
      1 / (8 * Real.log T) ≤ ‖∑ n ∈ Finset.Ioc N (2 * N), c' n * (n : ℂ) ^ (-ρ)‖) :
    let Cb : ℝ := (max 1 (C3 * Cd * Cd)) ^ Kmax
    let Cterm : ℝ := 6 * (Kmax : ℝ) * CHW *
      ((4 * Cb ^ 2 * (2 : ℝ) ^ (2 * Kmax) * ((Kmax : ℝ) ^ 2 * 12 ^ (2 * Kmax))) +
        2 * (4 * Cb ^ 2) ^ 7 * (2 : ℝ) ^ (7 * Kmax) * ((Kmax : ℝ) ^ 14 * 12 ^ (14 * Kmax)))
    (Kj.card : ℝ) ≤ (9 * T ^ δ) * (Cterm * (Real.log (4 * T)) ^ (14 * Kmax + 6) *
      T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ)) := by
  classical
  intro Cb Cterm
  have hT_pos : 0 < T := by linarith only [hT100]
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith only [hT100])
  have hlog4T_pos : 0 < Real.log (4 * T) := Real.log_pos (by linarith only [hT100])
  have hU_half_le_one : 3 / (2 * (3 * σ - 1)) / 2 ≤ 1 := by
    have hden : 0 < 2 * (3 * σ - 1) := by linarith only [hσ1]
    rw [div_le_one (by norm_num : (0 : ℝ) < 2), div_le_iff₀ hden]
    linarith only [hσ1]
  have hMtot : ∑ n ∈ Finset.Ioc N (2 * N), ‖c' n‖ ≤ 2 * C3 * T ^ 2 := by
    have hN_le_T : (N : ℝ) ≤ T := hN_hi.trans (by
      calc T ^ (3 / (2 * (3 * σ - 1)) / 2) ≤ T ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith only [hT100]) hU_half_le_one
        _ = T := Real.rpow_one T)
    calc ∑ n ∈ Finset.Ioc N (2 * N), ‖c' n‖
        ≤ ∑ n ∈ Finset.Ioc N (2 * N), (2 * C3 * (N : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : 1 ≤ n := by simp only [Finset.mem_Ioc] at hn; omega
          have hsig : (ArithmeticFunction.sigma 0 n : ℝ) ≤ (n : ℝ) := by
            rw [ArithmeticFunction.sigma_zero_apply]; exact_mod_cast Nat.card_divisors_le_self n
          have hn2N : (n : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hn).2
          calc ‖c' n‖ ≤ C3 * (ArithmeticFunction.sigma 0 n : ℝ) := hc'_bd n hn1
            _ ≤ C3 * (2 * (N : ℝ)) := mul_le_mul_of_nonneg_left (hsig.trans hn2N) hC3_pos.le
            _ = 2 * C3 * (N : ℝ) := by ring
      _ = 2 * C3 * (N : ℝ) ^ 2 := by
          rw [Finset.sum_const, Nat.card_Ioc, show 2 * N - N = N by omega, nsmul_eq_mul]; ring
      _ ≤ 2 * C3 * T ^ 2 := by gcongr
  have hHR : (2 * C3 * T ^ 2) * (Hβ / T ^ δ) ^ kβ ≤ (3 / 4) * (1 / (8 * Real.log T)) := by
    have hTdk : T ^ (10 : ℝ) ≤ (T ^ δ) ^ kβ := by
      rw [← Real.rpow_natCast (T ^ δ), ← Real.rpow_mul hT_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hT100])
        (by have := (div_le_iff₀ hδ0).mp hkβ_ge; linarith only [this])
    have hlog_le : Real.log T ≤ Real.log (4 * T) := Real.log_le_log hT_pos (by linarith only [hT100])
    rw [div_pow]
    calc (2 * C3 * T ^ 2) * (Hβ ^ kβ / (T ^ δ) ^ kβ)
        ≤ (2 * C3 * T ^ 2) * (Hβ ^ kβ / T ^ (10 : ℝ)) := by gcongr
      _ = (2 * C3 * Hβ ^ kβ) / T ^ (8 : ℝ) := by
          have hT2 : T ^ (2 : ℕ) / T ^ (10 : ℝ) = 1 / T ^ (8 : ℝ) := by
            rw [← Real.rpow_natCast, div_eq_div_iff (by positivity) (by positivity), one_mul,
              ← Real.rpow_add hT_pos]; norm_num
          calc (2 * C3 * T ^ 2) * (Hβ ^ kβ / T ^ (10 : ℝ))
              = (2 * C3 * Hβ ^ kβ) * (T ^ (2 : ℕ) / T ^ (10 : ℝ)) := by ring
            _ = (2 * C3 * Hβ ^ kβ) * (1 / T ^ (8 : ℝ)) := by rw [hT2]
            _ = _ := by ring
      _ ≤ (2 * C3 * Hβ ^ kβ) / (32 * C3 * Hβ ^ kβ * Real.log (4 * T)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hTβ_bd
      _ = 1 / (16 * Real.log (4 * T)) := by
          field_simp [hC3_pos.ne', (pow_pos hHβ_pos kβ).ne', hlog4T_pos.ne']; ring
      _ ≤ 1 / (16 * Real.log T) := div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hlog_le])
      _ ≤ (3 / 4) * (1 / (8 * Real.log T)) := by
          have hinv : 0 < 1 / Real.log T := by positivity
          linarith only [hinv, show 1 / (16 * Real.log T) = (1 / 16) * (1 / Real.log T) by ring,
            show (3 / 4) * (1 / (8 * Real.log T)) = (3 / 32) * (1 / Real.log T) by ring]
  have hTδ_le : T ^ δ ≤ T / 4 := by
    have hmul : 4 * T ^ δ ≤ T := by
      calc 4 * T ^ δ ≤ T ^ (1 - δ) * T ^ δ := by gcongr
        _ = T ^ ((1 - δ) + δ) := (Real.rpow_add hT_pos _ _).symm
        _ = T := by rw [sub_add_cancel, Real.rpow_one]
    linarith only [hmul]
  have hshift_ex : ∀ k ∈ Kj, ∃ γ' : ℝ,
      |(k : ℝ) - γ'| ≤ T ^ δ + 1 ∧ T / 2 ≤ γ' ∧ γ' ≤ 3 * T ∧
      1 / (12 * Real.log T) ≤
        ‖∑ n ∈ Finset.Ioc N (2 * N), c' n * (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (γ' : ℂ)))‖ := by
    intro k hk
    obtain ⟨ρ, hρ1, hρ2, hγ1, hγ2, hρk1, hρk2, hdet⟩ := hKj_ex k hk
    obtain ⟨γ', hdist, hval⟩ := beta_shift_dirichlet (by omega) c' (by linarith only [hσ1]) (by positivity)
      hHβ_pos (by positivity) kβ hMtot hHR hHkβ hρ1 (by linarith only [hρ2, hσ1]) hdet
    have h1 := abs_le.mp hdist
    refine ⟨γ', abs_le.mpr ⟨by linarith only [h1.1, hρk1, hρk2], by linarith only [h1.2, hρk1, hρk2]⟩,
      by linarith only [h1.2, hγ1, hTδ_le, hT_pos], by linarith only [h1.1, hγ2, hTδ_le, hT_pos], ?_⟩
    refine le_trans ?_ hval
    have hinv : 0 < 1 / Real.log T := by positivity
    linarith only [hinv, show 1 / (12 * Real.log T) = (1 / 12) * (1 / Real.log T) by ring,
      show (3 / 4) * (1 / (8 * Real.log T)) = (3 / 32) * (1 / Real.log T) by ring]
  let γ0 : ℕ → ℝ := fun k => if hk : k ∈ Kj then Classical.choose (hshift_ex k hk) else 0
  have hγ0 : ∀ k ∈ Kj, |(k : ℝ) - γ0 k| ≤ T ^ δ + 1 ∧ T / 2 ≤ γ0 k ∧ γ0 k ≤ 3 * T ∧
      1 / (12 * Real.log T) ≤
        ‖∑ n ∈ Finset.Ioc N (2 * N), c' n * (n : ℂ) ^ (-((σ : ℂ) + Complex.I * (γ0 k : ℂ)))‖ := by
    intro k hk; dsimp only [γ0]; rw [dif_pos hk]; exact Classical.choose_spec (hshift_ex k hk)
  let bin : ℕ → ℕ := fun k => ⌊γ0 k⌋₊
  set Ubin : Finset ℕ := Kj.image bin
  have hfiber_card : ∀ m ∈ Ubin, ((Kj.filter (fun k => bin k = m)).card : ℝ) ≤ 9 * T ^ δ := by
    intro m _
    set F := Kj.filter (fun k => bin k = m)
    set D : ℕ := ⌊T ^ δ⌋₊ + 3
    have hsub : F ⊆ Finset.Icc (m - D) (m + D) := by
      intro k hk
      have ⟨hkKj, hbin⟩ := Finset.mem_filter.mp hk
      have hspec := hγ0 k hkKj
      have hfl1 : (m : ℝ) ≤ γ0 k := by rw [← hbin]; exact Nat.floor_le (by linarith only [hspec.2.1, hT_pos])
      have hfl2 : γ0 k < (m : ℝ) + 1 := by rw [← hbin]; exact Nat.lt_floor_add_one _
      have hdist := abs_le.mp hspec.1
      have hDR : T ^ δ + 2 < (D : ℝ) := by
        dsimp [D]; push_cast; linarith only [Nat.lt_floor_add_one (T ^ δ)]
      have hlo : (m : ℝ) - (D : ℝ) ≤ (k : ℝ) := by linarith only [hfl1, hfl2, hdist.1, hdist.2, hDR]
      have hhi : (k : ℝ) ≤ (m : ℝ) + (D : ℝ) := by linarith only [hfl1, hfl2, hdist.1, hdist.2, hDR]
      refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
      · by_cases hmD : m ≤ D
        · omega
        · have : ((m - D : ℕ) : ℝ) = (m : ℝ) - (D : ℝ) := by rw [Nat.cast_sub (by omega)]
          exact_mod_cast (by linarith only [this, hlo] : ((m - D : ℕ) : ℝ) ≤ (k : ℝ))
      · exact_mod_cast (by push_cast; exact hhi : (k : ℝ) ≤ ((m + D : ℕ) : ℝ))
    have hc : F.card ≤ 2 * D + 1 := by
      calc F.card ≤ (Finset.Icc (m - D) (m + D)).card := Finset.card_le_card hsub
        _ = m + D + 1 - (m - D) := Nat.card_Icc _ _
        _ ≤ 2 * D + 1 := by omega
    have hDR_le : (D : ℝ) ≤ T ^ δ + 3 := by
      dsimp [D]; push_cast; linarith only [Nat.floor_le (by positivity : 0 ≤ T ^ δ)]
    have h1_le : (1 : ℝ) ≤ T ^ δ := Real.one_le_rpow (by linarith only [hT100]) hδ0.le
    have hcR : (F.card : ℝ) ≤ 2 * (D : ℝ) + 1 := by exact_mod_cast hc
    linarith only [hcR, hDR_le, h1_le]
  have hKj_le_Ubin : (Kj.card : ℝ) ≤ (9 * T ^ δ) * (Ubin.card : ℝ) := by
    have hpart : (Kj.card : ℝ) = ∑ m ∈ Ubin, ((Kj.filter (fun k => bin k = m)).card : ℝ) := by
      have hnat : Kj.card = ∑ m ∈ Ubin, (Kj.filter (fun k => bin k = m)).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := bin) (t := Ubin)
          (fun k hk => Finset.mem_image_of_mem bin hk)]
      exact_mod_cast hnat
    rw [hpart]
    calc ∑ m ∈ Ubin, ((Kj.filter (fun k => bin k = m)).card : ℝ)
        ≤ ∑ _m ∈ Ubin, (9 * T ^ δ) := Finset.sum_le_sum hfiber_card
      _ = (9 * T ^ δ) * (Ubin.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hrep : ∀ m ∈ Ubin, ∃ k ∈ Kj, bin k = m := fun m hm => Finset.mem_image.mp hm
  let γ : ℕ → ℝ := fun m => if hm : m ∈ Ubin then γ0 (Classical.choose (hrep m hm)) else 0
  have hUbin_bd := single_block_shifted_bin_bound hCHW_pos hCHW hδ0 hδ_hi hC3_pos hCd_ge1
    hKmax_ge hKmax_pos hdiv hσ1 hσ2 hT100 hN_ge2 hN_lo hN_hi c' hc'_bd Ubin γ
    (fun m hm => by
      dsimp only [γ]; rw [dif_pos hm]
      set k := Classical.choose (hrep m hm)
      have hk : k ∈ Kj ∧ bin k = m := Classical.choose_spec (hrep m hm)
      have hspec := hγ0 k hk.1
      refine ⟨?_, ?_, hspec.2.1, hspec.2.2.1⟩
      · rw [← hk.2]; exact Nat.floor_le (by linarith only [hspec.2.1, hT_pos])
      · rw [← hk.2]; exact (Nat.lt_floor_add_one _).le)
    (fun m hm => by
      dsimp only [γ]; rw [dif_pos hm]
      exact (hγ0 _ (Classical.choose_spec (hrep m hm)).1).2.2.2)
  exact hKj_le_Ubin.trans (mul_le_mul_of_nonneg_left hUbin_bd (by positivity))

lemma huxley_upper_band_large (ε : ℝ) (hε0 : 0 < ε) (hε_hi : ε ≤ 1 / 10) :
    ∃ Tmin : ℝ, 100 ≤ Tmin ∧ ∀ σ T : ℝ,
      9 / 10 < σ → σ ≤ 1 → Tmin ≤ T →
      (Complex.zeroCountOn riemannZeta
        {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} : ℝ) ≤
        T ^ (3 * (1 - σ) / (3 * σ - 1) + ε) := by
  classical
  set δ : ℝ := ε / 500
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  have hδ_hi : δ ≤ 1 / 5000 := by dsimp [δ]; linarith
  -- Gather all analytic inputs (all constants depend ONLY on ε)
  obtain ⟨Aloc, hAloc_pos, hAloc⟩ := local_count
  obtain ⟨C3, T3, hC3_pos, hDet⟩ := detection δ hδ0 (by linarith)
  obtain ⟨CW, hCW_pos, hCW⟩ := WeylSubconvexity.weyl_subconvexity
  obtain ⟨CHW, hCHW_pos, hCHW⟩ := HalaszWeyl.halasz_weyl_large_values
  set Kmax : ℕ := ⌈2 / δ⌉₊ + 1
  have hKmax_ge : 2 / δ ≤ (Kmax : ℝ) := by
    dsimp [Kmax]; push_cast; linarith [Nat.le_ceil (2 / δ)]
  have hKmax_pos : 1 ≤ Kmax := by omega
  obtain ⟨Cd, hCd_ge1, hdiv⟩ := divisor_count_bound (δ / (2 * (Kmax : ℝ))) (by positivity)
  set kβ : ℕ := ⌈10 / δ⌉₊ + 1
  set Hβ : ℝ := 8 * (kβ : ℝ)
  have hkβ_ge : 10 / δ ≤ (kβ : ℝ) := by
    dsimp [kβ]; push_cast; linarith [Nat.le_ceil (10 / δ)]
  have hkβ_pos : 1 ≤ kβ := by omega
  have hHβ_pos : 0 < Hβ := by dsimp [Hβ]; positivity
  have hHkβ : (3 / 4 : ℝ) < (Hβ / (Hβ + 1)) ^ kβ := by
    have hrew : Hβ / (Hβ + 1) = 1 + (-(1 / (Hβ + 1))) := by
      field_simp [(by linarith : Hβ + 1 ≠ 0)]; ring
    rw [hrew]
    have hbern := one_add_mul_le_pow (a := -(1 / (Hβ + 1))) (by
      have : 1 / (Hβ + 1) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      linarith) kβ
    have hsmall : (kβ : ℝ) * (1 / (Hβ + 1)) < 1 / 4 := by
      rw [mul_one_div, div_lt_iff₀ (by linarith)]
      dsimp [Hβ]; linarith
    linarith
  -- Compute master polylog constant and choose large thresholds T_i(ε)
  set Cb : ℝ := (max 1 (C3 * Cd * Cd)) ^ Kmax
  set Cterm : ℝ := 6 * (Kmax : ℝ) * CHW *
    ((4 * Cb ^ 2 * (2 : ℝ) ^ (2 * Kmax) * ((Kmax : ℝ) ^ 2 * 12 ^ (2 * Kmax))) +
      2 * (4 * Cb ^ 2) ^ 7 * (2 : ℝ) ^ (7 * Kmax) * ((Kmax : ℝ) ^ 14 * 12 ^ (14 * Kmax)))
  have hCterm_nn : 0 ≤ Cterm := by dsimp [Cterm]; positivity
  -- Threshold 1: X = T^δ ≥ max (max T3 16) 1 and T^(δ/2) ≥ 4
  obtain ⟨TX1, hTX1_ge, hTX1⟩ := rpow_dominates_log_pow (δ / 2) (by positivity) 0 (max (max T3 16) 4)
  -- Threshold 2: Type II integral < 1/2: 20 * C3 * CW * (log (4*T))^2 ≤ (1/2) * T^((3/10)*δ)
  obtain ⟨TII, hTII_ge, hTII⟩ := rpow_dominates_log_pow ((3 / 10) * δ) (by positivity) 2 (40 * C3 * CW)
  -- Threshold 3: beta_shift Mtot * (Hβ / T^δ)^kβ ≤ (3/4)/(8 log T):
  -- We bound Mtot ≤ 2 * C3 * T^2 and need 2 * C3 * Hβ^kβ * 16 * log(4*T) ≤ T^8 (since δ*kβ ≥ 10 -> T^(2 - 10) = T^(-8))
  obtain ⟨Tβ, hTβ_ge, hTβ⟩ := rpow_dominates_log_pow 8 (by norm_num) 1 (32 * C3 * Hβ ^ kβ)
  -- Threshold 4: T^δ ≤ T / 4 (i.e., 4 ≤ T^(1 - δ))
  obtain ⟨Tsh, hTsh_ge, hTsh⟩ := rpow_dominates_log_pow (1 - δ) (by linarith) 0 4
  -- Threshold 5: Master polylog absorption:
  -- 36 * Aloc * Cterm * (log (4*T))^(14*Kmax + 8) ≤ T^δ
  obtain ⟨Tfin, hTfin_ge, hTfin⟩ := rpow_dominates_log_pow δ hδ0 (14 * Kmax + 8) (40 * Aloc * Cterm + 1)
  set Tmin : ℝ := max (max (max 100 TX1) (max TII Tβ)) (max Tsh Tfin)
  refine ⟨Tmin, le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)),
    fun σ T hσ1 hσ2 hT => ?_⟩
  have hT100 : 100 ≤ T := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hT
  have hT_TX1 : TX1 ≤ T := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hT
  have hT_TII : TII ≤ T := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hT
  have hT_Tβ : Tβ ≤ T := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _))) hT
  have hT_Tsh : Tsh ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT_Tfin : Tfin ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT_pos : 0 < T := by linarith
  have hlogT_pos : 0 < Real.log T := Real.log_pos (by linarith)
  have hbud := exponent_budget_9_10 hσ1 hσ2 hδ0 hδ_hi
  set U : ℝ := 3 / (2 * (3 * σ - 1))
  set α : ℝ := 1 / (6 * σ - 3)
  set X : ℝ := T ^ δ
  set Y : ℝ := T ^ (α + 2 * δ)
  have hTd2_ge : max (max T3 16) 4 ≤ T ^ (δ / 2) := by
    have := hTX1 T hT_TX1; simpa using this
  have hX_ge_T3 : T3 ≤ X := by
    have h1 : T3 ≤ T ^ (δ / 2) := (le_max_left _ _).trans ((le_max_left _ _).trans hTd2_ge)
    have h2 : T ^ (δ / 2) ≤ T ^ δ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact h1.trans h2
  have hX_ge16 : 16 ≤ X := by
    have h1 : (16 : ℝ) ≤ T ^ (δ / 2) := (le_max_right _ _).trans ((le_max_left _ _).trans hTd2_ge)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith))
  have hX_le_Y : X ≤ Y := Real.rpow_le_rpow_of_exponent_le (by linarith) hbud.2.2.2.2.2.2.2.2.1
  have hY_le_T : Y ≤ T := by
    calc Y = T ^ (α + 2 * δ) := rfl
      _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hbud.2.2.2.2.2.2.2.1
      _ = T := Real.rpow_one T
  have hY_pow_hi : Y ^ (1 + δ) ≤ T ^ (U / 2) := by
    dsimp [Y]
    rw [← Real.rpow_mul hT_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hbud.2.2.2.2.1
  have hX_le_T : X ≤ T := hX_le_Y.trans hY_le_T
  -- Apply H3Proof.detection with X, Y
  obtain ⟨c, hc_bd, hDet_ρ⟩ := hDet X Y hX_ge_T3 hX_le_Y
  -- Show Type II integral ≤ 1/2 for every zero ρ in the band, so Type I sum ≥ 1/2
  have hTypeI : ∀ ρ : ℂ, riemannZeta ρ = 0 → σ ≤ ρ.re → ρ.re ≤ 1 → T < ρ.im → ρ.im ≤ 2 * T →
      1 / 2 ≤ ‖∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y ^ (1 + δ)⌋₊, c n * (n : ℂ) ^ (-ρ)‖ := by
    intro ρ hρ0 hρ1 _hρ2 hγ1 hγ2
    have hdet1 := hDet_ρ ρ hρ0 (by linarith) (by linarith) (by
      calc Y ≤ T := hY_le_T
        _ ≤ T ^ 2 := by nlinarith only [hT100]
        _ ≤ ρ.im ^ 2 := by nlinarith only [hT100, hγ1])
    have hII_small := typeII_integral_le_half hC3_pos hCW_pos hCW hδ0 hδ_hi hσ1 hσ2
      hT100 hX_ge16 (hTII T hT_TII) hρ1 hγ1 hγ2
    linarith
  -- Split Ioc ⌊X⌋₊ ⌊Y^(1+δ)⌋₊ into dyadic blocks Ioc (2^j) (2 * 2^j), j ∈ Icc Jlo Jhi
  set c' : ℕ → ℂ := fun n => if ⌊X⌋₊ < n ∧ n ≤ ⌊Y ^ (1 + δ)⌋₊ then c n else 0
  have hc'_bd : ∀ n : ℕ, 1 ≤ n → ‖c' n‖ ≤ C3 * (ArithmeticFunction.sigma 0 n : ℝ) := by
    intro n _; dsimp [c']; split_ifs
    · exact hc_bd n
    · rw [norm_zero]; positivity
  set Jlo : ℕ := Nat.log 2 ⌊X⌋₊
  set Jhi : ℕ := Nat.log 2 ⌊Y ^ (1 + δ)⌋₊
  have hXfl_ge4 : 4 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hYfl_ge : ⌊X⌋₊ ≤ ⌊Y ^ (1 + δ)⌋₊ := by
    refine Nat.floor_mono ?_
    calc X ≤ Y := hX_le_Y
      _ = Y ^ (1 : ℝ) := (Real.rpow_one Y).symm
      _ ≤ Y ^ (1 + δ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hJlo_le_Jhi : Jlo ≤ Jhi := Nat.log_mono_right hYfl_ge
  have hJcard : ((Finset.Icc Jlo Jhi).card : ℝ) ≤ 4 * Real.log T := by
    have h2J : (2 : ℝ) ^ Jhi ≤ T := by
      have h1 : 2 ^ Jhi ≤ ⌊Y ^ (1 + δ)⌋₊ := Nat.pow_log_le_self 2 (by omega)
      have h2 : (⌊Y ^ (1 + δ)⌋₊ : ℝ) ≤ T ^ (U / 2) := (Nat.floor_le (by positivity)).trans hY_pow_hi
      have h3 : T ^ (U / 2) ≤ T := by
        calc T ^ (U / 2) ≤ T ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hbud.2.2.2.2.2.2.1])
          _ = T := Real.rpow_one T
      exact (by exact_mod_cast h1 : (2 : ℝ) ^ Jhi ≤ _).trans (h2.trans h3)
    have hlog := Real.log_le_log (by positivity) h2J
    rw [Real.log_pow] at hlog
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hJhi_le : (Jhi : ℝ) ≤ 2 * Real.log T := by
      nlinarith only [hlog, hlog2, Nat.cast_nonneg (α := ℝ) Jhi]
    have hlogT_ge1 : (1 : ℝ) ≤ Real.log T := by
      have : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
      have := Real.log_le_log (Real.exp_pos 1) this; rwa [Real.log_exp] at this
    have hc : (Finset.Icc Jlo Jhi).card ≤ Jhi + 1 := by rw [Nat.card_Icc]; omega
    have hcR : ((Finset.Icc Jlo Jhi).card : ℝ) ≤ (Jhi : ℝ) + 1 := by exact_mod_cast hc
    linarith
  have hdyad_sum : ∀ ρ : ℂ,
      ∑ n ∈ Finset.Ioc ⌊X⌋₊ ⌊Y ^ (1 + δ)⌋₊, c n * (n : ℂ) ^ (-ρ) =
      ∑ j ∈ Finset.Icc Jlo Jhi, ∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), c' n * (n : ℂ) ^ (-ρ) := by
    intro ρ
    have hdisj : Set.PairwiseDisjoint (Finset.Icc Jlo Jhi : Set ℕ) (fun j => Finset.Ioc (2 ^ j) (2 * 2 ^ j)) := by
      intro j1 _ j2 _ hne; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro n h1 h2; simp only [Finset.mem_Ioc] at h1 h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : 2 * 2 ^ j1 ≤ 2 ^ j2 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      · have : 2 * 2 ^ j2 ≤ 2 ^ j1 := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
    rw [← Finset.sum_biUnion hdisj]
    have hsub : Finset.Ioc ⌊X⌋₊ ⌊Y ^ (1 + δ)⌋₊ ⊆
        (Finset.Icc Jlo Jhi).biUnion (fun j => Finset.Ioc (2 ^ j) (2 * 2 ^ j)) := by
      intro n hn
      simp only [Finset.mem_Ioc] at hn
      rw [Finset.mem_biUnion]
      set j := Nat.log 2 (n - 1)
      refine ⟨j, Finset.mem_Icc.mpr ⟨Nat.log_mono_right (by omega), Nat.log_mono_right (by omega)⟩,
        Finset.mem_Ioc.mpr ⟨?_, ?_⟩⟩
      · change 2 ^ Nat.log 2 (n - 1) < n
        have hpow := Nat.pow_log_le_self 2 (by omega : n - 1 ≠ 0); omega
      · change n ≤ 2 * 2 ^ Nat.log 2 (n - 1)
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n - 1)
        rw [pow_succ'] at hlt; omega
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun n hn => ?_
      dsimp [c']; rw [if_pos (Finset.mem_Ioc.mp hn)]
    · intro n _ hnot
      dsimp [c']; rw [if_neg (by simpa [Finset.mem_Ioc] using hnot), zero_mul]
  -- Count zeros in S_band via unit boxes k ∈ Icc ⌊T⌋₊ ⌊2*T⌋₊
  set Sband : Set ℂ := {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T}
  have hboxes : (Complex.zeroCountOn riemannZeta Sband : ℝ) ≤
      ∑ k ∈ Finset.Icc ⌊T⌋₊ ⌊2 * T⌋₊,
        (Complex.zeroCountOn riemannZeta (Sband ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ (k : ℝ) + 1}) : ℝ) := by
    exact_mod_cast Ingham.zc_le_boxes (S := Sband) (a := T) (b := 2 * T) hT_pos.le
      (Ingham.bx_bdd σ T (2 * T)) (fun z hz => ⟨hz.2.2.1, hz.2.2.2⟩)
  -- Occupied unit boxes Occ
  set Occ : Finset ℕ := (Finset.Icc ⌊T⌋₊ ⌊2 * T⌋₊).filter
    (fun k => Complex.zeroCountOn riemannZeta (Sband ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ (k : ℝ) + 1}) ≠ 0)
  have hOcc_sub : Occ ⊆ Finset.Icc ⌊T⌋₊ ⌊2 * T⌋₊ := Finset.filter_subset _ _
  have hOcc_sum : (Complex.zeroCountOn riemannZeta Sband : ℝ) ≤
      (Occ.card : ℝ) * (Aloc * Real.log (4 * T)) := by
    refine hboxes.trans ?_
    have hflt : ∑ k ∈ Finset.Icc ⌊T⌋₊ ⌊2 * T⌋₊,
        (Complex.zeroCountOn riemannZeta (Sband ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ (k : ℝ) + 1}) : ℝ) =
        ∑ k ∈ Occ,
          (Complex.zeroCountOn riemannZeta (Sband ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ (k : ℝ) + 1}) : ℝ) := by
      symm
      refine Finset.sum_subset hOcc_sub fun k hk hnot => ?_
      have h0 : Complex.zeroCountOn riemannZeta (Sband ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ (k : ℝ) + 1}) = 0 := by
        by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨hk, hne⟩)
      simp [h0]
    rw [hflt]
    calc ∑ k ∈ Occ,
          (Complex.zeroCountOn riemannZeta (Sband ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ (k : ℝ) + 1}) : ℝ)
        ≤ ∑ _k ∈ Occ, (Aloc * Real.log (4 * T)) := by
          refine Finset.sum_le_sum fun (k : ℕ) (hk : k ∈ Occ) => ?_
          have hk_le : (k : ℝ) ≤ 2 * T := by
            have hk_fl : k ≤ ⌊2 * T⌋₊ := (Finset.mem_Icc.mp (hOcc_sub hk)).2
            exact (by exact_mod_cast hk_fl : (k : ℝ) ≤ (⌊2 * T⌋₊ : ℝ)).trans (Nat.floor_le (by linarith only [hT_pos]))
          have hsub : Sband ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ (k : ℝ) + 1} ⊆
              {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ (k : ℝ) + 1} :=
            fun z hz => ⟨by linarith only [hz.1.1, hσ1], hz.1.2.1, hz.2.1, hz.2.2⟩
          have hmono : (Complex.zeroCountOn riemannZeta (Sband ∩ {z : ℂ | (k : ℝ) < z.im ∧ z.im ≤ (k : ℝ) + 1}) : ℝ) ≤
              (Complex.zeroCountOn riemannZeta
                {z : ℂ | 1 / 2 ≤ z.re ∧ z.re ≤ 1 ∧ (k : ℝ) < z.im ∧ z.im ≤ (k : ℝ) + 1} : ℝ) := by
            exact_mod_cast Ingham.zc_mono hsub (Ingham.bx_bdd (1 / 2) (k : ℝ) ((k : ℝ) + 1))
          have haloc_k := hAloc k
          refine hmono.trans (haloc_k.trans ?_)
          gcongr
          linarith only [hk_le, hT100]
      _ = (Occ.card : ℝ) * (Aloc * Real.log (4 * T)) := by rw [Finset.sum_const, nsmul_eq_mul]
  -- Each k ∈ Occ has a zero ρ_k in Sband ∩ box(k), hence belongs to some dyadic block j ∈ Icc Jlo Jhi
  let Kblock : ℕ → Finset ℕ := fun j =>
    Occ.filter (fun k => ∃ ρ ∈ Sband, (k : ℝ) < ρ.im ∧ ρ.im ≤ (k : ℝ) + 1 ∧
      1 / (8 * Real.log T) ≤ ‖∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), c' n * (n : ℂ) ^ (-ρ)‖)
  have hOcc_cov : Occ ⊆ (Finset.Icc Jlo Jhi).biUnion Kblock := by
    intro k hk
    rw [Finset.mem_biUnion]
    obtain ⟨ρ, hρ_mem, hρ0⟩ := Ingham.exists_zero (Finset.mem_filter.mp hk).2
    have hti := hTypeI ρ hρ0 hρ_mem.1.1 hρ_mem.1.2.1 hρ_mem.1.2.2.1 hρ_mem.1.2.2.2
    rw [hdyad_sum ρ] at hti
    have hsum_le := hti.trans (norm_sum_le _ _)
    by_contra hno
    push Not at hno
    have hlt : ∑ j ∈ Finset.Icc Jlo Jhi,
        ‖∑ n ∈ Finset.Ioc (2 ^ j) (2 * 2 ^ j), c' n * (n : ℂ) ^ (-ρ)‖ <
        ∑ _j ∈ Finset.Icc Jlo Jhi, (1 / (8 * Real.log T)) := by
      refine Finset.sum_lt_sum (fun j hj => ?_) ⟨Jlo, Finset.mem_Icc.mpr ⟨le_rfl, hJlo_le_Jhi⟩, ?_⟩
      · have hnot := hno j hj
        dsimp only [Kblock] at hnot
        rw [Finset.mem_filter] at hnot
        exact le_of_not_ge fun h => hnot ⟨hk, ρ, hρ_mem.1, hρ_mem.2.1, hρ_mem.2.2, h⟩
      · have hnot := hno Jlo (Finset.mem_Icc.mpr ⟨le_rfl, hJlo_le_Jhi⟩)
        dsimp only [Kblock] at hnot
        rw [Finset.mem_filter] at hnot
        exact lt_of_not_ge fun h => hnot ⟨hk, ρ, hρ_mem.1, hρ_mem.2.1, hρ_mem.2.2, h⟩
    rw [Finset.sum_const, nsmul_eq_mul] at hlt
    have hle_half : ((Finset.Icc Jlo Jhi).card : ℝ) * (1 / (8 * Real.log T)) ≤ 1 / 2 := by
      calc ((Finset.Icc Jlo Jhi).card : ℝ) * (1 / (8 * Real.log T))
          ≤ (4 * Real.log T) * (1 / (8 * Real.log T)) := by gcongr
        _ = 1 / 2 := by field_simp [hlogT_pos.ne']; ring
    linarith
  -- Bound each Kblock j for fixed j ∈ Icc Jlo Jhi
  have hKj_bd : ∀ j ∈ Finset.Icc Jlo Jhi,
      ((Kblock j).card : ℝ) ≤
      (9 * T ^ δ) * (Cterm * (Real.log (4 * T)) ^ (14 * Kmax + 6) *
        T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ)) := by
    intro j hj
    set N : ℕ := 2 ^ j
    have hj_mem := Finset.mem_Icc.mp hj
    have hN_ge2 : 2 ≤ N := by
      have h1 : 2 ≤ 2 ^ Jlo := by
        have : 2 ≤ Nat.log 2 ⌊X⌋₊ := by
          have : 2 ^ 2 ≤ ⌊X⌋₊ := by norm_num; exact hXfl_ge4
          exact Nat.le_log_of_pow_le (by norm_num) this
        calc 2 ≤ 2 ^ 2 := by norm_num
          _ ≤ 2 ^ Jlo := Nat.pow_le_pow_right (by norm_num) this
      exact h1.trans (Nat.pow_le_pow_right (by norm_num) hj_mem.1)
    have hN_lo : T ^ (δ / 2) ≤ (N : ℝ) := by
      have h1 : ⌊X⌋₊ < 2 * 2 ^ Jlo := by
        have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊X⌋₊
        rwa [pow_succ'] at hlt
      have h2 : X / 4 ≤ (2 ^ Jlo : ℝ) := by
        have hfl := Nat.lt_floor_add_one X
        have h1R : (⌊X⌋₊ : ℝ) ≤ 2 * (2 ^ Jlo : ℝ) := by exact_mod_cast h1.le
        linarith only [hfl, h1R, hX_ge16]
      have h3 : (2 ^ Jlo : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by norm_num) hj_mem.1
      have h4 : (4 : ℝ) ≤ T ^ (δ / 2) := (le_max_right _ _).trans hTd2_ge
      have hXeq : X = T ^ (δ / 2) * T ^ (δ / 2) := by
        dsimp [X]; rw [← Real.rpow_add hT_pos]; congr 1; ring
      have h5 : T ^ (δ / 2) ≤ X / 4 := by
        rw [hXeq]; nlinarith only [h4, Real.rpow_pos_of_pos hT_pos (δ / 2)]
      linarith only [h2, h3, h5]
    have hN_hi : (N : ℝ) ≤ T ^ (U / 2) := by
      have h1 : N ≤ ⌊Y ^ (1 + δ)⌋₊ :=
        (Nat.pow_le_pow_right (by norm_num) hj_mem.2).trans (Nat.pow_log_le_self 2 (by omega))
      exact (by exact_mod_cast h1 : (N : ℝ) ≤ _).trans ((Nat.floor_le (by positivity)).trans hY_pow_hi)
    have hTβ_use : 32 * C3 * Hβ ^ kβ * Real.log (4 * T) ≤ T ^ (8 : ℝ) := by
      have h := hTβ T hT_Tβ; rwa [pow_one] at h
    have hTsh_use : 4 ≤ T ^ (1 - δ) := by
      have h := hTsh T hT_Tsh; simpa only [pow_zero, mul_one] using h
    exact single_dyadic_box_bound hCHW_pos hCHW hδ0 hδ_hi hC3_pos hCd_ge1 hKmax_ge hKmax_pos
      hkβ_ge hHβ_pos hHkβ hdiv hσ1 hσ2 hT100 hTβ_use hTsh_use hN_ge2 hN_lo hN_hi c' hc'_bd (Kblock j)
      (fun k hk => by
        dsimp only [Kblock] at hk
        obtain ⟨ρ, hρS, hρk1, hρk2, hdet⟩ := (Finset.mem_filter.mp hk).2
        exact ⟨ρ, hρS.1, hρS.2.1, hρS.2.2.1, hρS.2.2.2, hρk1, hρk2, hdet⟩)
  -- Combine hOcc_sum, hOcc_cov, hKj_bd, hJcard, and Tfin
  have hlog4T_pos : 0 < Real.log (4 * T) := Real.log_pos (by linarith only [hT100])
  have hOcc_card : (Occ.card : ℝ) ≤
      (4 * Real.log T) * ((9 * T ^ δ) * (Cterm * (Real.log (4 * T)) ^ (14 * Kmax + 6) *
        T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ))) := by
    have hnat : Occ.card ≤ ∑ j ∈ Finset.Icc Jlo Jhi, (Kblock j).card := by
      calc Occ.card ≤ ((Finset.Icc Jlo Jhi).biUnion Kblock).card := Finset.card_le_card hOcc_cov
        _ ≤ ∑ j ∈ Finset.Icc Jlo Jhi, (Kblock j).card := Finset.card_biUnion_le
    calc (Occ.card : ℝ)
        ≤ ∑ j ∈ Finset.Icc Jlo Jhi, ((Kblock j).card : ℝ) := by exact_mod_cast hnat
      _ ≤ ∑ _j ∈ Finset.Icc Jlo Jhi,
            ((9 * T ^ δ) * (Cterm * (Real.log (4 * T)) ^ (14 * Kmax + 6) *
              T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ))) := Finset.sum_le_sum hKj_bd
      _ = ((Finset.Icc Jlo Jhi).card : ℝ) * ((9 * T ^ δ) * (Cterm * (Real.log (4 * T)) ^ (14 * Kmax + 6) *
            T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hJcard (by positivity)
  have hlog_le : Real.log T ≤ Real.log (4 * T) := Real.log_le_log hT_pos (by linarith only [hT100])
  have hfin_bd := hTfin T hT_Tfin
  calc (Complex.zeroCountOn riemannZeta Sband : ℝ)
      ≤ (Occ.card : ℝ) * (Aloc * Real.log (4 * T)) := hOcc_sum
    _ ≤ ((4 * Real.log (4 * T)) * ((9 * T ^ δ) * (Cterm * (Real.log (4 * T)) ^ (14 * Kmax + 6) *
          T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ)))) * (Aloc * Real.log (4 * T)) := by
        refine mul_le_mul (hOcc_card.trans ?_) le_rfl (by positivity) (by positivity)
        have hrhs_nn : 0 ≤ (9 * T ^ δ) * (Cterm * (Real.log (4 * T)) ^ (14 * Kmax + 6) *
            T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ)) := by positivity
        exact mul_le_mul_of_nonneg_right (by linarith only [hlog_le]) hrhs_nn
    _ = (36 * Aloc * Cterm * (Real.log (4 * T)) ^ (14 * Kmax + 8)) *
          (T ^ δ * T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ)) := by
        rw [show (14 * Kmax + 8 : ℕ) = (14 * Kmax + 6) + 1 + 1 by omega, pow_succ, pow_succ]
        ring
    _ ≤ T ^ δ * (T ^ δ * T ^ (3 * (1 - σ) / (3 * σ - 1) + 7 * δ)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hnn : 0 ≤ (Real.log (4 * T)) ^ (14 * Kmax + 8) := pow_nonneg (Real.log_nonneg (by linarith)) _
        have hAC : 0 ≤ Aloc * Cterm := by positivity
        have : 36 * Aloc * Cterm ≤ 40 * Aloc * Cterm + 1 := by linarith only [hAC]
        exact (mul_le_mul_of_nonneg_right this hnn).trans hfin_bd
    _ = T ^ (3 * (1 - σ) / (3 * σ - 1) + 9 * δ) := by
        rw [← Real.rpow_add hT_pos, ← Real.rpow_add hT_pos]; congr 1; ring
    _ ≤ T ^ (3 * (1 - σ) / (3 * σ - 1) + ε) := by
        refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
        dsimp [δ]; linarith

/- ### 6. Full Band Estimate & Dyadic Summation -> OMA.solution -/

lemma huxley_upper_band :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ σ T : ℝ,
      9 / 10 < σ → σ ≤ 1 → 2 ≤ T →
      (Complex.zeroCountOn riemannZeta
        {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} : ℝ) ≤
        C * T ^ (3 * (1 - σ) / (3 * σ - 1) + ε) := by
  intro ε hε
  set ε0 : ℝ := min ε (1 / 10)
  have hε0_pos : 0 < ε0 := lt_min hε (by norm_num)
  have hε0_hi : ε0 ≤ 1 / 10 := min_le_right _ _
  have hε0_le : ε0 ≤ ε := min_le_left _ _
  obtain ⟨Tmin, hTmin, hlarge⟩ := huxley_upper_band_large ε0 hε0_pos hε0_hi
  set C : ℝ := max 1 ((zetaZeroCount (9 / 10) (2 * Tmin) : ℝ) + 1)
  refine ⟨C, by positivity, fun σ T hσ1 hσ2 hT => ?_⟩
  have hexp_nn : 0 ≤ 3 * (1 - σ) / (3 * σ - 1) + ε := by
    have : 0 ≤ 3 * (1 - σ) / (3 * σ - 1) := div_nonneg (by linarith) (by linarith)
    linarith
  by_cases hT_ge : Tmin ≤ T
  · calc (Complex.zeroCountOn riemannZeta
            {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} : ℝ)
        ≤ T ^ (3 * (1 - σ) / (3 * σ - 1) + ε0) := hlarge σ T hσ1 hσ2 hT_ge
      _ ≤ T ^ (3 * (1 - σ) / (3 * σ - 1) + ε) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ ≤ C * T ^ (3 * (1 - σ) / (3 * σ - 1) + ε) :=
          le_mul_of_one_le_left (by positivity) (le_max_left _ _)
  · push Not at hT_ge
    have hsub : {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} ⊆
        {z : ℂ | 9 / 10 ≤ z.re ∧ z.re ≤ 1 ∧ 0 < z.im ∧ z.im ≤ 2 * Tmin} :=
      fun z hz => ⟨by linarith [hz.1], hz.2.1, by linarith [hz.2.2.1], by linarith [hz.2.2.2]⟩
    have hmono : (Complex.zeroCountOn riemannZeta
        {z : ℂ | σ ≤ z.re ∧ z.re ≤ 1 ∧ T < z.im ∧ z.im ≤ 2 * T} : ℝ) ≤
        (zetaZeroCount (9 / 10) (2 * Tmin) : ℝ) := by
      exact_mod_cast Ingham.zc_mono hsub (Ingham.bx_bdd (9 / 10) 0 (2 * Tmin))
    have hTpow : (1 : ℝ) ≤ T ^ (3 * (1 - σ) / (3 * σ - 1) + ε) :=
      Real.one_le_rpow (by linarith) hexp_nn
    have hCle : (zetaZeroCount (9 / 10) (2 * Tmin) : ℝ) ≤ C :=
      le_trans (by linarith) (le_max_right _ _)
    nlinarith [Nat.cast_nonneg (α := ℝ) (zetaZeroCount (9 / 10) (2 * Tmin))]

lemma power_two_bounds {T : ℝ} (hT : 2 ≤ T) :
    ∃ k : ℕ, 2 ≤ (2 : ℝ) ^ (k + 1) ∧ T ≤ (2 : ℝ) ^ (k + 1) ∧ (2 : ℝ) ^ (k + 1) ≤ 2 * T := by
  classical
  let P (k : ℕ) := T ≤ (2 : ℝ) ^ (k + 1)
  have hP : ∃ k, P k := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt T (by norm_num : (1 : ℝ) < 2)
    exact ⟨k, hk.le.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_succ k))⟩
  let k := Nat.find hP
  have hk : P k := Nat.find_spec hP
  refine ⟨k, ?_, hk, ?_⟩
  · simpa using (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ k + 1 by omega))
  · by_cases hk0 : k = 0
    · rw [hk0]; norm_num; linarith
    · have hSmall := Nat.find_min hP (show k - 1 < Nat.find hP from Nat.sub_lt (Nat.pos_of_ne_zero hk0) (by decide))
      change ¬ T ≤ (2 : ℝ) ^ ((k - 1) + 1) at hSmall
      rw [show k - 1 + 1 = k by omega] at hSmall
      rw [pow_succ, mul_comm]
      exact mul_le_mul_of_nonneg_left (lt_of_not_ge hSmall).le (by norm_num)

theorem huxley_upper_main :
    OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R1.H2 := by
  intro ε hε
  obtain ⟨C, hC, hband⟩ := huxley_upper_band ε hε
  let base := (zetaZeroCount (9 / 10) 2 : ℝ)
  let K := base + C / ((2 : ℝ) ^ ε - 1)
  have hε2 : 1 < (2 : ℝ) ^ ε := Real.one_lt_rpow (by norm_num) hε
  have hε2' : 0 < (2 : ℝ) ^ ε - 1 := sub_pos.mpr hε2
  have hbase : 0 ≤ base := by positivity
  have hK : 0 < K := add_pos_of_nonneg_of_pos hbase (div_pos hC hε2')
  refine ⟨K * (2 : ℝ) ^ (1 + ε), by positivity, ?_⟩
  intro σ T hσ0 hσ1 hT
  let a := 3 * (1 - σ) / (3 * σ - 1) + ε
  have hσpos : 0 < 3 * σ - 1 := by linarith
  have he_nonneg : 0 ≤ 3 * (1 - σ) / (3 * σ - 1) := div_nonneg (by linarith) hσpos.le
  have hεa : ε ≤ a := by dsimp [a]; linarith
  have ha : 0 < a := hε.trans_le hεa
  have hae : a ≤ 1 + ε := by
    have h1 : 3 * (1 - σ) / (3 * σ - 1) ≤ 1 := by
      rw [div_le_one hσpos]; linarith
    dsimp [a]; linarith
  have hGa : (2 : ℝ) ^ ε ≤ (2 : ℝ) ^ a := Real.rpow_le_rpow_of_exponent_le (by norm_num) hεa
  have hRec : K + C ≤ K * (2 : ℝ) ^ a := by
    have hQuot : C / ((2 : ℝ) ^ ε - 1) ≤ K := le_add_of_nonneg_left hbase
    have hQ := (div_le_iff₀ hε2').mp hQuot
    have hdiff := mul_le_mul_of_nonneg_left hGa hK.le
    linarith
  have hDyadic (k : ℕ) :
      (zetaZeroCount σ ((2 : ℝ) ^ (k + 1)) : ℝ) ≤ K * ((2 : ℝ) ^ (k + 1)) ^ a := by
    induction k with
    | zero =>
      norm_num only [zero_add, pow_one]
      have hb : (zetaZeroCount σ 2 : ℝ) ≤ base := by
        dsimp only [base]
        exact_mod_cast Ingham.count_mono (le_of_lt hσ0) le_rfl
      refine hb.trans ?_
      have hKbase : base ≤ K := le_add_of_nonneg_right (div_pos hC hε2').le
      exact hKbase.trans (le_mul_of_one_le_right hK.le (Real.one_le_rpow (by norm_num) ha.le))
    | succ k ih =>
      let s := (2 : ℝ) ^ (k + 1)
      have hs : 2 ≤ s := by
        change 2 ≤ (2 : ℝ) ^ (k + 1)
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ k + 1 by omega)
      have he : (2 : ℝ) ^ (k.succ + 1) = 2 * s := by
        change (2 : ℝ) ^ (k + 1 + 1) = 2 * (2 : ℝ) ^ (k + 1)
        rw [pow_succ, mul_comm]
      rw [he, Ingham.count_split σ s (by linarith), Nat.cast_add]
      calc _ ≤ K * s ^ a + C * s ^ a := add_le_add ih (hband σ s hσ0 hσ1 hs)
        _ = (K + C) * s ^ a := (add_mul _ _ _).symm
        _ ≤ (K * (2 : ℝ) ^ a) * s ^ a := mul_le_mul_of_nonneg_right hRec (by positivity)
        _ = _ := by rw [Real.mul_rpow (by norm_num) (by positivity), mul_assoc]
  obtain ⟨k, _, hk, hk'⟩ := power_two_bounds hT
  have hcount : (zetaZeroCount σ T : ℝ) ≤ (zetaZeroCount σ ((2 : ℝ) ^ (k + 1)) : ℝ) := by
    exact_mod_cast Ingham.count_mono le_rfl hk
  change (zetaZeroCount σ T : ℝ) ≤ K * (2 : ℝ) ^ (1 + ε) * T ^ a
  calc _ ≤ K * ((2 : ℝ) ^ (k + 1)) ^ a := hcount.trans (hDyadic k)
    _ ≤ K * (2 * T) ^ a := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hk' ha.le) hK.le
    _ = K * (2 : ℝ) ^ a * T ^ a := by rw [Real.mul_rpow (by norm_num) (by linarith), mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) hae) hK.le)
      (by positivity)

end HuxleyUpper

theorem OMA.solution : OMA.R_DensityHypothesis_guth_maynard_zero_density_R1_H2_R1.H2 :=
  HuxleyUpper.huxley_upper_main

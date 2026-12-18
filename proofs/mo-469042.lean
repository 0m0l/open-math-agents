/-
Copyright 2026 The Open Math Agents Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import OMAStatements.S_mo_469042
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Prod

/-!
# Proof of `mo-469042`: Image of trace operator on `W^{2,1}(ℝ²)`

We prove all four parts of `OMA.S_mo_469042.main`:
1. `∀ g, g ∈ traceImage ↔ InB111 g` (Mironescu–Russ / Uspenskii characterization):
   - Direct trace (`InW21WithTrace u g → InB111 g`) via shifted mollification, the
     second-difference identity `u(0,y) = (u(0,y)-2u(h,y)+u(2h,y)) + 2u(h,y) - u(2h,y)`,
     and Fatou's lemma.
   - Converse extension (`InB111 g → g ∈ traceImage ∧ InW11 g`) via the linear double-mollifier
     extension `u(x, y) = η(x) * ((ρ * ρ)_x * g)(y)`, using the convolution factorization
     `-(z (ρ*ρ))'' = 2 (ψ * ρ')` and Young's inequality for `∂_{xy} u`.
2. `∀ g, g ∈ traceImage → InW11 g`.
3. `∃ g, InW11 g ∧ g ∉ traceImage`, via the lacunary Fourier series
   `g(y) = (∑_{k≥1} (1/k) 16^{-k} sin(16^k y)) * ψ(y)` using `L^2` completeness for `g ∈ W^{1,1}`
   and orthogonality against `sin(16^m y)` on dyadic bands `I_m` to get `‖g‖_{B^1_{1,1}} ≥ ∑ 1/m = ∞`.
4. `∀ R, ∃ g ∈ traceImage, R < ∫ y, g y`, using positive multiples of a smooth bump.
-/

namespace OMA.P_mo_469042

open MeasureTheory Filter Topology Set Finset
open scoped ContDiff ENNReal

open OMA.S_mo_469042

/-! ### Section 1: Even Smooth Mollifier, Cutoff & `L^1` Mollification Convergence -/

noncomputable def rawBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def rawBumpFn (z : ℝ) : ℝ := (rawBump z + rawBump (-z)) / 2

noncomputable def rawBumpMass : ℝ := ∫ z : ℝ, rawBumpFn z

lemma rawBumpFn_contDiff : ContDiff ℝ ∞ rawBumpFn :=
  (rawBump.contDiff.add (rawBump.contDiff.comp contDiff_neg)).div_const 2

lemma rawBumpFn_nonneg (z : ℝ) : 0 ≤ rawBumpFn z :=
  div_nonneg (add_nonneg rawBump.nonneg rawBump.nonneg) (by norm_num)

lemma rawBumpFn_le_one (z : ℝ) : rawBumpFn z ≤ 1 := by
  unfold rawBumpFn
  linarith [rawBump.le_one (x := z), rawBump.le_one (x := -z)]

lemma rawBumpFn_even (z : ℝ) : rawBumpFn (-z) = rawBumpFn z := by
  simp only [rawBumpFn, neg_neg, add_comm]

lemma rawBumpFn_eq_zero_of_abs_ge {z : ℝ} (hz : 1 / 2 ≤ |z|) : rawBumpFn z = 0 := by
  have h1 : rawBump z = 0 := rawBump.zero_of_le_dist (by simpa [Real.dist_eq, rawBump] using hz)
  have h2 : rawBump (-z) = 0 := rawBump.zero_of_le_dist (by simpa [Real.dist_eq, rawBump] using hz)
  simp [rawBumpFn, h1, h2]

lemma rawBumpFn_hasCompactSupport : HasCompactSupport rawBumpFn := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 / 2 : ℝ)) (b := 1 / 2)) ?_
  intro z hz
  by_contra hnot
  have hge : 1 / 2 ≤ |z| := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact hz (rawBumpFn_eq_zero_of_abs_ge hge)

lemma rawBumpMass_pos : 0 < rawBumpMass := by
  unfold rawBumpMass
  have hcont : Continuous rawBumpFn := rawBumpFn_contDiff.continuous
  have hint : Integrable rawBumpFn volume := hcont.integrable_of_hasCompactSupport rawBumpFn_hasCompactSupport
  have h0 : 0 < rawBumpFn (0 : ℝ) := by
    unfold rawBumpFn
    rw [neg_zero, rawBump.one_of_mem_closedBall (Metric.mem_closedBall_self rawBump.rIn_pos.le)]
    norm_num
  exact integral_pos_of_integrable_nonneg_nonzero hcont hint rawBumpFn_nonneg h0.ne'

/-- Standard even `C_c^∞(ℝ)` mollifier supported in `[-1/2, 1/2]` with total integral `1`. -/
noncomputable def ρ (z : ℝ) : ℝ := rawBumpFn z / rawBumpMass

lemma ρ_contDiff : ContDiff ℝ ∞ ρ :=
  rawBumpFn_contDiff.div_const rawBumpMass

lemma ρ_hasCompactSupport : HasCompactSupport ρ :=
  rawBumpFn_hasCompactSupport.mul_right

lemma ρ_nonneg (z : ℝ) : 0 ≤ ρ z :=
  div_nonneg (rawBumpFn_nonneg z) rawBumpMass_pos.le

lemma ρ_even (z : ℝ) : ρ (-z) = ρ z := by
  simp only [ρ, rawBumpFn_even]

lemma ρ_eq_zero_of_abs_ge {z : ℝ} (hz : 1 / 2 ≤ |z|) : ρ z = 0 := by
  simp only [ρ, rawBumpFn_eq_zero_of_abs_ge hz, zero_div]

lemma ρ_tsupport_subset : tsupport ρ ⊆ Icc (-1 / 2 : ℝ) (1 / 2) := by
  refine closure_minimal ?_ isClosed_Icc
  intro z hz
  by_contra hnot
  have hge : 1 / 2 ≤ |z| := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact hz (ρ_eq_zero_of_abs_ge hge)

lemma integral_ρ : ∫ z : ℝ, ρ z = 1 := by
  simp only [ρ, integral_div]
  exact div_self rawBumpMass_pos.ne'

lemma integrable_ρ : Integrable ρ volume :=
  ρ_contDiff.continuous.integrable_of_hasCompactSupport ρ_hasCompactSupport

/-- Scaled mollifier `ρ_ε(z) = ε⁻¹ * ρ(z / ε)`. -/
noncomputable def ρs (ε z : ℝ) : ℝ := ε⁻¹ * ρ (z / ε)

lemma ρs_nonneg {ε : ℝ} (hε : 0 < ε) (z : ℝ) : 0 ≤ ρs ε z :=
  mul_nonneg (inv_nonneg.mpr hε.le) (ρ_nonneg _)

lemma ρs_even (ε z : ℝ) : ρs ε (-z) = ρs ε z := by
  simp only [ρs, neg_div, ρ_even]

lemma ρs_eq_zero_of_abs_ge {ε z : ℝ} (hε : 0 < ε) (hz : ε / 2 ≤ |z|) : ρs ε z = 0 := by
  unfold ρs
  have h1 : 1 / 2 ≤ |z / ε| := by
    rw [abs_div, abs_of_pos hε, div_le_div_iff₀ (by norm_num) hε]
    linarith
  rw [ρ_eq_zero_of_abs_ge h1, mul_zero]

lemma integral_ρs {ε : ℝ} (hε : 0 < ε) : ∫ z : ℝ, ρs ε z = 1 := by
  unfold ρs
  rw [integral_const_mul]
  simp_rw [div_eq_mul_inv]
  rw [Measure.integral_comp_mul_right (fun z => ρ z) ε⁻¹]
  simp [abs_of_pos hε, integral_ρ, hε.ne']

lemma integrable_ρs {ε : ℝ} (hε : 0 < ε) : Integrable (ρs ε) volume := by
  have hcont : Continuous (ρs ε) :=
    (ρ_contDiff.continuous.comp (continuous_id.div_const ε)).const_mul ε⁻¹
  have hsupp : HasCompactSupport (ρs ε) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -ε / 2) (b := ε / 2)) ?_
    intro z hz
    by_contra hnot
    have hge : ε / 2 ≤ |z| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact hz (ρs_eq_zero_of_abs_ge hε hge)
  exact hcont.integrable_of_hasCompactSupport hsupp

/-- Smooth cutoff `η ∈ C_c^∞(ℝ)` with `η = 1` on `[-1, 1]` and `η = 0` outside `(-2, 2)`. -/
noncomputable def ηBump : ContDiffBump (0 : ℝ) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

noncomputable def η (x : ℝ) : ℝ := ηBump x

lemma η_contDiff : ContDiff ℝ ∞ η := ηBump.contDiff
lemma η_hasCompactSupport : HasCompactSupport η := ηBump.hasCompactSupport
lemma η_nonneg (x : ℝ) : 0 ≤ η x := ηBump.nonneg
lemma η_le_one (x : ℝ) : η x ≤ 1 := ηBump.le_one

lemma η_eq_one_of_abs_le {x : ℝ} (hx : |x| ≤ 1) : η x = 1 :=
  ηBump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, ηBump] using hx)

lemma η_eq_zero_of_abs_ge {x : ℝ} (hx : 2 ≤ |x|) : η x = 0 :=
  ηBump.zero_of_le_dist (by simpa [Real.dist_eq, ηBump] using hx)

/-- Basic 1D integration by parts for compactly supported `C^1` functions. -/
lemma integral_deriv_eq_zero_of_hasCompactSupport {f : ℝ → ℝ}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) :
    ∫ x : ℝ, deriv f x = 0 := by
  obtain ⟨R, hR⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set M := max R 0 + 1
  have hM : R < M := by linarith [le_max_left R 0]
  have hzero : ∀ x : ℝ, M ≤ |x| → f x = 0 := by
    intro x hx
    by_contra hne0
    have hmem := hR (subset_tsupport f hne0)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    linarith
  have hdzero : ∀ x : ℝ, M < |x| → deriv f x = 0 := by
    intro x hx
    have hev : f =ᶠ[𝓝 x] 0 := by
      filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds hx] with y hy
      exact hzero y hy.le
    rw [hev.deriv_eq]; simp
  have hcont : Continuous (deriv f) := hf.continuous_deriv le_rfl
  have hint : Integrable (deriv f) volume :=
    hcont.integrable_of_hasCompactSupport hsupp.deriv
  have heq : ∫ x : ℝ, deriv f x = ∫ x in (-M)..M, deriv f x := by
    rw [intervalIntegral.integral_of_le (by linarith [le_max_right R 0])]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at hx
    rcases hx with hle | hgt
    · by_cases hlt : x < -M
      · exact hdzero x (by rw [abs_of_neg (by linarith [le_max_right R 0])]; linarith)
      · have hxm : x = -M := le_antisymm hle (not_lt.mp hlt)
        -- continuity at -M from left
        have hlim : Tendsto (deriv f) (𝓝[<] (-M)) (𝓝 (deriv f (-M))) :=
          hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
        have hlim0 : Tendsto (deriv f) (𝓝[<] (-M)) (𝓝 0) := by
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with y hy
          have hyM : y < -M := hy
          have hMpos : 0 < M := by linarith [le_max_right R 0]
          exact (hdzero y (by rw [abs_of_neg (by linarith)]; linarith)).symm
        rw [hxm]; exact tendsto_nhds_unique hlim hlim0
    · exact hdzero x (by rw [abs_of_pos (by linarith [le_max_right R 0])]; linarith)
  rw [heq, intervalIntegral.integral_deriv_eq_sub
    (fun x _ => hf.differentiable (by simp) x) (hcont.intervalIntegrable _ _)]
  rw [hzero M (by rw [abs_of_pos (by linarith [le_max_right R 0])]),
      hzero (-M) (by rw [abs_neg, abs_of_pos (by linarith [le_max_right R 0])]), sub_self]

/-- `L^1` translation continuity: `∫ |g(y - t) - g(y)| dy → 0` as `t → 0`. -/
lemma tendsto_l1_translate {g : ℝ → ℝ} (hg : Integrable g volume) :
    Tendsto (fun t : ℝ => ∫ y : ℝ, |g (y - t) - g y|) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds_nhds]
  intro ε hε
  obtain ⟨φ, hφ_supp, hφ_l1, hφ_cont, hφ_int⟩ :=
    hg.exists_hasCompactSupport_integral_sub_le (show (0 : ℝ) < ε / 4 by linarith)
  obtain ⟨R, hR⟩ := hφ_supp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set M := max R 0 + 2
  have hM0 : 0 < M := by positivity
  have hφ_zero : ∀ y : ℝ, M - 1 ≤ |y| → φ y = 0 := by
    intro y hy
    by_contra hne
    have hmem := hR (subset_tsupport φ hne)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at hmem
    linarith [le_max_left R 0]
  have huc : UniformContinuous φ := hφ_supp.uniformContinuous_of_continuous hφ_cont
  rw [Metric.uniformContinuous_iff] at huc
  obtain ⟨δ1, hδ1_pos, hδ1⟩ := huc (ε / (4 * (2 * M))) (by positivity)
  refine ⟨min δ1 1, lt_min hδ1_pos zero_lt_one, fun t ht => ?_⟩
  rw [Real.dist_eq, sub_zero] at ht ⊢
  have ht1 : |t| < 1 := lt_of_lt_of_le ht (min_le_right _ _)
  have htδ : |t| < δ1 := lt_of_lt_of_le ht (min_le_left _ _)
  have hint_gt : Integrable (fun y => g (y - t)) volume := hg.comp_sub_right t
  have hint_φt : Integrable (fun y => φ (y - t)) volume := hφ_int.comp_sub_right t
  have hnn : 0 ≤ ∫ y : ℝ, |g (y - t) - g y| := integral_nonneg fun _ => abs_nonneg _
  rw [abs_of_nonneg hnn]
  have htri : ∀ y : ℝ, |g (y - t) - g y| ≤
      |g (y - t) - φ (y - t)| + |φ (y - t) - φ y| + |φ y - g y| := fun y => by
    have h1 := abs_add_le (g (y - t) - φ (y - t)) (φ (y - t) - φ y)
    have h2 := abs_add_le (g (y - t) - φ y) (φ y - g y)
    have he1 : g (y - t) - g y = (g (y - t) - φ y) + (φ y - g y) := by ring
    have he2 : g (y - t) - φ y = (g (y - t) - φ (y - t)) + (φ (y - t) - φ y) := by ring
    rw [he1, he2]; rw [he2] at h2; linarith
  have h1 : ∫ y : ℝ, |g (y - t) - g y| ≤
      (∫ y : ℝ, |g (y - t) - φ (y - t)|) + (∫ y : ℝ, |φ (y - t) - φ y|) +
      (∫ y : ℝ, |φ y - g y|) := by
    have hA : Integrable (fun y => |g (y - t) - g y|) volume := (hint_gt.sub hg).abs
    have hB : Integrable (fun y => |g (y - t) - φ (y - t)|) volume := (hint_gt.sub hint_φt).abs
    have hC : Integrable (fun y => |φ (y - t) - φ y|) volume := (hint_φt.sub hφ_int).abs
    have hD : Integrable (fun y => |φ y - g y|) volume := (hφ_int.sub hg).abs
    calc ∫ y : ℝ, |g (y - t) - g y|
        ≤ ∫ y : ℝ, (|g (y - t) - φ (y - t)| + |φ (y - t) - φ y| + |φ y - g y|) :=
          integral_mono hA ((hB.add hC).add hD) htri
      _ = (∫ y : ℝ, (|g (y - t) - φ (y - t)| + |φ (y - t) - φ y|)) + ∫ y : ℝ, |φ y - g y| :=
          integral_add (hB.add hC) hD
      _ = _ := by rw [integral_add hB hC]
  have hB_le : ∫ y : ℝ, |g (y - t) - φ (y - t)| ≤ ε / 4 := by
    have heq : (∫ y : ℝ, |g (y - t) - φ (y - t)|) = ∫ y : ℝ, |g y - φ y| :=
      integral_sub_right_eq_self (fun y => |g y - φ y|) t
    rw [heq]
    simpa [Real.norm_eq_abs] using hφ_l1
  have hD_le : ∫ y : ℝ, |φ y - g y| ≤ ε / 4 := by
    simpa [Real.norm_eq_abs, abs_sub_comm] using hφ_l1
  have hC_le : ∫ y : ℝ, |φ (y - t) - φ y| ≤ ε / 4 := by
    have hsupp_diff : ∀ y : ℝ, y ∉ Icc (-M) M → |φ (y - t) - φ y| = 0 := by
      intro y hy
      simp only [Set.mem_Icc, not_and_or, not_le] at hy
      have hyM : M < |y| := by
        rcases hy with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      have hyt : M - 1 ≤ |y - t| := by
        have := abs_sub_abs_le_abs_sub y t
        linarith
      rw [hφ_zero (y - t) hyt, hφ_zero y (by linarith), sub_self, abs_zero]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_diff]
    have hpt : ∀ y ∈ Icc (-M) M, |φ (y - t) - φ y| ≤ ε / (4 * (2 * M)) := by
      intro y _
      have hd : dist (y - t) y < δ1 := by simpa [Real.dist_eq] using htδ
      exact (hδ1 hd).le
    have hle : ∫ y in Icc (-M) M, |φ (y - t) - φ y| ≤
        ∫ _ in Icc (-M) M, (ε / (4 * (2 * M))) := by
      refine setIntegral_mono_on ((hint_φt.sub hφ_int).abs.integrableOn)
        (integrableOn_const (by simp)) measurableSet_Icc hpt
    have hvol : ∫ _ in Icc (-M) M, (ε / (4 * (2 * M))) = ε / 4 := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
      field_simp [hM0.ne']
      ring
    linarith
  linarith

/-- `L^1` convergence of mollification: `∫ y, |(∫ z, ρs ε (y - b) * g b) - g y| → 0` as `ε → 0^+`. -/
lemma tendsto_l1_mollify {g : ℝ → ℝ} (hg : Integrable g volume) :
    Tendsto (fun ε : ℝ => ∫ y : ℝ, |(∫ b : ℝ, ρs ε (y - b) * g b) - g y|) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  have htr := tendsto_l1_translate hg
  rw [Metric.tendsto_nhds_nhds] at htr
  obtain ⟨r, hr_pos, hr⟩ := htr (δ / 2) (by positivity)
  refine ⟨r, hr_pos, fun ε hε_pos hε_lt => ?_⟩
  have hε0 : 0 < ε := hε_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hε_lt
  rw [Real.dist_eq, sub_zero]
  have hnn : 0 ≤ ∫ y : ℝ, |(∫ b : ℝ, ρs ε (y - b) * g b) - g y| :=
    integral_nonneg fun _ => abs_nonneg _
  rw [abs_of_nonneg hnn]
  -- Change of variables b = y + t (using ρs even): ∫ b, ρs ε (y - b) * g b = ∫ t, ρs ε t * g (y + t)
  have hcov : ∀ y : ℝ, (∫ b : ℝ, ρs ε (y - b) * g b) - g y =
      ∫ t : ℝ, ρs ε t * (g (y + t) - g y) := by
    intro y
    have h1 : (∫ b : ℝ, ρs ε (y - b) * g b) = ∫ t : ℝ, ρs ε t * g (y + t) := by
      have heven : (fun b : ℝ => ρs ε (y - b) * g b) = fun b => ρs ε (b - y) * g b := by
        ext b; rw [← ρs_even, neg_sub]
      rw [heven, ← integral_add_left_eq_self (fun b => ρs ε (b - y) * g b) y]
      congr 1; ext t; rw [add_sub_cancel_left]
    have h2 : g y = ∫ t : ℝ, ρs ε t * g y := by
      rw [integral_mul_const, integral_ρs hε0, one_mul]
    have hint1 : Integrable (fun t : ℝ => ρs ε t * g (y + t)) volume := by
      have hbd : ∀ t : ℝ, ‖ρs ε t * g (y + t)‖ ≤ (ε⁻¹ * 1 / rawBumpMass) * ‖g (y + t)‖ := by
        intro t
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (ρs_nonneg hε0 t)]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        unfold ρs ρ
        have : rawBumpFn (t / ε) ≤ 1 := rawBumpFn_le_one (t / ε)
        have hbd1 : ε⁻¹ * (rawBumpFn (t / ε) / rawBumpMass) ≤ ε⁻¹ * (1 / rawBumpMass) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this rawBumpMass_pos.le) (by positivity)
        have hbd2 : ε⁻¹ * (1 / rawBumpMass) = ε⁻¹ * 1 / rawBumpMass := by ring
        linarith
      have hm : AEStronglyMeasurable (fun t => ρs ε t * g (y + t)) volume :=
        ((ρ_contDiff.continuous.comp (continuous_id.div_const ε)).const_mul ε⁻¹).aestronglyMeasurable.mul
          (hg.comp_add_left y).aestronglyMeasurable
      exact ((hg.comp_add_left y).norm.const_mul _).mono' hm (Eventually.of_forall hbd)
    have hint2 : Integrable (fun t : ℝ => ρs ε t * g y) volume :=
      (integrable_ρs hε0).mul_const (g y)
    calc (∫ b : ℝ, ρs ε (y - b) * g b) - g y
        = (∫ t : ℝ, ρs ε t * g (y + t)) - ∫ t : ℝ, ρs ε t * g y := by rw [h1, ← h2]
      _ = ∫ t : ℝ, (ρs ε t * g (y + t) - ρs ε t * g y) := (integral_sub hint1 hint2).symm
      _ = ∫ t : ℝ, ρs ε t * (g (y + t) - g y) := by congr 1; ext t; ring
  simp_rw [hcov]
  -- Fubini on (y, t) ↦ ρs ε t * |g (y + t) - g y|
  have hF_int : Integrable (fun p : ℝ × ℝ => ρs ε p.2 * |g (p.1 + p.2) - g p.1|)
      (volume.prod volume) := by
    have hρs_int : Integrable (ρs ε) volume := integrable_ρs hε0
    have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => ρs ε p.2 * g (p.1 + p.2)) (volume.prod volume) := by
      have hadd : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + p.2, p.2)) (volume.prod volume) (volume.prod volume) :=
        measurePreserving_add_prod volume volume
      have hg_prod : AEStronglyMeasurable (fun p : ℝ × ℝ => g p.1) (volume.prod volume) :=
        hg.aestronglyMeasurable.comp_fst
      exact hρs_int.aestronglyMeasurable.comp_snd.mul (hg_prod.comp_measurePreserving hadd)
    have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => ρs ε p.2 * g p.1) (volume.prod volume) :=
      hρs_int.aestronglyMeasurable.comp_snd.mul hg.aestronglyMeasurable.comp_fst
    have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => ρs ε p.2 * |g (p.1 + p.2) - g p.1|) (volume.prod volume) := by
      have : (fun p : ℝ × ℝ => ρs ε p.2 * |g (p.1 + p.2) - g p.1|) =
          fun p => ‖ρs ε p.2 * g (p.1 + p.2) - ρs ε p.2 * g p.1‖ := by
        ext p; rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_of_nonneg (ρs_nonneg hε0 p.2)]
      rw [this]; exact (hm1.sub hm2).norm
    rw [integrable_prod_iff' hmeas]
    refine ⟨Eventually.of_forall fun t => ?_, ?_⟩
    · exact ((hg.comp_add_right t).sub hg).abs.const_mul (ρs ε t)
    · have hbd : ∀ t : ℝ, ‖∫ y : ℝ, ‖ρs ε t * |g (y + t) - g y|‖‖ ≤
          (2 * ∫ y, |g y|) * ρs ε t := by
        intro t
        have heq_norm : (fun y : ℝ => ‖ρs ε t * |g (y + t) - g y|‖) =
            fun y => ρs ε t * |g (y + t) - g y| := by
          ext y; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ρs_nonneg hε0 t) (abs_nonneg _))]
        rw [heq_norm, integral_const_mul, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (ρs_nonneg hε0 t), abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
        have htri : ∫ y : ℝ, |g (y + t) - g y| ≤ 2 * ∫ y, |g y| := by
          have hle : ∫ y : ℝ, |g (y + t) - g y| ≤
              (∫ y : ℝ, |g (y + t)|) + ∫ y : ℝ, |g y| := by
            rw [← integral_add (hg.comp_add_right t).abs hg.abs]
            exact integral_mono ((hg.comp_add_right t).sub hg).abs
              ((hg.comp_add_right t).abs.add hg.abs) fun y => abs_sub _ _
          rw [integral_add_right_eq_self (fun y => |g y|) t] at hle
          linarith
        nlinarith [ρs_nonneg hε0 t]
      exact (hρs_int.const_mul _).mono'
        (hmeas.norm.prod_swap.integral_prod_right')
        (Eventually.of_forall hbd)
  have hle1 : ∫ y : ℝ, |∫ t : ℝ, ρs ε t * (g (y + t) - g y)| ≤
      ∫ y : ℝ, ∫ t : ℝ, ρs ε t * |g (y + t) - g y| := by
    refine integral_mono ?_ hF_int.integral_prod_left fun y => ?_
    · refine hF_int.integral_prod_left.mono' ?_ (Eventually.of_forall fun y => ?_)
      · have hρs_int : Integrable (ρs ε) volume := integrable_ρs hε0
        have hadd : MeasurePreserving (fun p : ℝ × ℝ => (p.1 + p.2, p.2)) (volume.prod volume) (volume.prod volume) :=
          measurePreserving_add_prod volume volume
        have hm1 : AEStronglyMeasurable (fun p : ℝ × ℝ => ρs ε p.2 * g (p.1 + p.2)) (volume.prod volume) :=
          hρs_int.aestronglyMeasurable.comp_snd.mul (hg.aestronglyMeasurable.comp_fst.comp_measurePreserving hadd)
        have hm2 : AEStronglyMeasurable (fun p : ℝ × ℝ => ρs ε p.2 * g p.1) (volume.prod volume) :=
          hρs_int.aestronglyMeasurable.comp_snd.mul hg.aestronglyMeasurable.comp_fst
        have hdiff : AEStronglyMeasurable (fun p : ℝ × ℝ => ρs ε p.2 * (g (p.1 + p.2) - g p.1)) (volume.prod volume) :=
          (hm1.sub hm2).congr (Eventually.of_forall fun p => by simp [mul_sub])
        exact hdiff.integral_prod_right'.norm
      · simp only [Real.norm_eq_abs, abs_abs]
        calc |∫ t : ℝ, ρs ε t * (g (y + t) - g y)|
            ≤ ∫ t : ℝ, |ρs ε t * (g (y + t) - g y)| := abs_integral_le_integral_abs
          _ = ∫ t : ℝ, ρs ε t * |g (y + t) - g y| := by
              congr 1; ext t; rw [abs_mul, abs_of_nonneg (ρs_nonneg hε0 t)]
    · calc |∫ t : ℝ, ρs ε t * (g (y + t) - g y)|
          ≤ ∫ t : ℝ, |ρs ε t * (g (y + t) - g y)| := abs_integral_le_integral_abs
        _ = ∫ t : ℝ, ρs ε t * |g (y + t) - g y| := by
            congr 1; ext t; rw [abs_mul, abs_of_nonneg (ρs_nonneg hε0 t)]
  rw [integral_integral_swap hF_int] at hle1
  have hle2 : (∫ t : ℝ, ∫ y : ℝ, ρs ε t * |g (y + t) - g y|) ≤ δ / 2 := by
    have hpt : ∀ t : ℝ, (∫ y : ℝ, ρs ε t * |g (y + t) - g y|) ≤ ρs ε t * (δ / 2) := by
      intro t
      rw [integral_const_mul]
      by_cases ht : |t| < ε / 2
      · refine mul_le_mul_of_nonneg_left ?_ (ρs_nonneg hε0 t)
        have hneg : (∫ y : ℝ, |g (y + t) - g y|) = ∫ y : ℝ, |g (y - (-t)) - g y| := by
          congr 1; ext y; rw [sub_neg_eq_add]
        rw [hneg]
        have ht_r : dist (-t) 0 < r := by rw [Real.dist_eq, sub_zero, abs_neg]; linarith
        have hlt := hr ht_r
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hlt
        exact hlt.le
      · rw [ρs_eq_zero_of_abs_ge hε0 (not_lt.mp ht), zero_mul, zero_mul]
    have hρs_int : Integrable (ρs ε) volume := integrable_ρs hε0
    calc ∫ t : ℝ, ∫ y : ℝ, ρs ε t * |g (y + t) - g y|
        ≤ ∫ t : ℝ, ρs ε t * (δ / 2) :=
          integral_mono hF_int.integral_prod_right (hρs_int.mul_const _) hpt
      _ = (∫ t : ℝ, ρs ε t) * (δ / 2) := integral_mul_const _ _
      _ = δ / 2 := by rw [integral_ρs hε0, one_mul]
  linarith

/-! ### Section 2: Direct Trace Theorem (`InW21WithTrace u g → InB111 g`) -/

/-- 1D second-difference bound via iterated FTC:
`|f(a + 2h) - 2 f(a + h) + f(a)| ≤ ∫ t in 0..h, ∫ s in (a + t)..(a + t + h), |f'' s|`. -/
lemma abs_second_diff_le_iterated {f f' f'' : ℝ → ℝ} {a h : ℝ} (hh : 0 < h)
    (hf : ∀ t ∈ Icc a (a + 2 * h), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc a (a + 2 * h), HasDerivAt f' (f'' t) t)
    (hcont' : ContinuousOn f' (Icc a (a + 2 * h)))
    (hcont'' : ContinuousOn f'' (Icc a (a + 2 * h))) :
    |f (a + 2 * h) - 2 * f (a + h) + f a| ≤
      ∫ t in (0 : ℝ)..h, ∫ s in (a + t)..(a + t + h), |f'' s| := by
  have h1 : f (a + 2 * h) - f (a + h) = ∫ t in (0 : ℝ)..h, f' (a + h + t) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) h, HasDerivAt (fun u => f (a + h + u)) (f' (a + h + t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hh.le] at ht
      have hmem : a + h + t ∈ Icc a (a + 2 * h) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simpa [Function.comp_def] using (hf _ hmem).comp t ((hasDerivAt_id t).const_add (a + h))
    have hc : ContinuousOn (fun t => f' (a + h + t)) (uIcc (0 : ℝ) h) := by
      rw [Set.uIcc_of_le hh.le]
      exact hcont'.comp (continuousOn_const.add continuousOn_id)
        fun t ht => ⟨by linarith [ht.1, hh], by linarith [ht.2, hh]⟩
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    simpa [show a + h + h = a + 2 * h by ring] using heq.symm
  have h2 : f (a + h) - f a = ∫ t in (0 : ℝ)..h, f' (a + t) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) h, HasDerivAt (fun u => f (a + u)) (f' (a + t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hh.le] at ht
      have hmem : a + t ∈ Icc a (a + 2 * h) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      simpa [Function.comp_def] using (hf _ hmem).comp t ((hasDerivAt_id t).const_add a)
    have hc : ContinuousOn (fun t => f' (a + t)) (uIcc (0 : ℝ) h) := by
      rw [Set.uIcc_of_le hh.le]
      exact hcont'.comp (continuousOn_const.add continuousOn_id)
        fun t ht => ⟨by linarith [ht.1, hh], by linarith [ht.2, hh]⟩
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable).symm
  have hdiff : f (a + 2 * h) - 2 * f (a + h) + f a =
      ∫ t in (0 : ℝ)..h, (f' (a + h + t) - f' (a + t)) := by
    have hc1 : ContinuousOn (fun t => f' (a + h + t)) (uIcc (0 : ℝ) h) := by
      rw [Set.uIcc_of_le hh.le]
      exact hcont'.comp (continuousOn_const.add continuousOn_id)
        fun t ht => ⟨by linarith [ht.1, hh], by linarith [ht.2, hh]⟩
    have hc2 : ContinuousOn (fun t => f' (a + t)) (uIcc (0 : ℝ) h) := by
      rw [Set.uIcc_of_le hh.le]
      exact hcont'.comp (continuousOn_const.add continuousOn_id)
        fun t ht => ⟨by linarith [ht.1, hh], by linarith [ht.2, hh]⟩
    rw [intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable, ← h1, ← h2]
    ring
  rw [hdiff]
  have hinner : ∀ t ∈ Icc (0 : ℝ) h,
      |f' (a + h + t) - f' (a + t)| ≤ ∫ s in (a + t)..(a + t + h), |f'' s| := by
    intro t ht
    have hd : ∀ s ∈ uIcc (a + t) (a + t + h), HasDerivAt f' (f'' s) s := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      exact hf' s ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    have hc : ContinuousOn f'' (uIcc (a + t) (a + t + h)) := by
      rw [Set.uIcc_of_le (by linarith)]
      exact hcont''.mono fun s hs => ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    rw [show a + h + t = a + t + h by ring]
    rw [← heq]
    exact intervalIntegral.abs_integral_le_integral_abs (by linarith : a + t ≤ a + t + h)
  have hle1 : |∫ t in (0 : ℝ)..h, (f' (a + h + t) - f' (a + t))| ≤
      ∫ t in (0 : ℝ)..h, |f' (a + h + t) - f' (a + t)| :=
    intervalIntegral.abs_integral_le_integral_abs hh.le
  refine hle1.trans ?_
  have hc_abs : ContinuousOn (fun t => |f' (a + h + t) - f' (a + t)|) (uIcc (0 : ℝ) h) := by
    rw [Set.uIcc_of_le hh.le]
    exact ((hcont'.comp (by fun_prop : ContinuousOn (fun t => a + h + t) (Icc 0 h))
      fun t ht => ⟨by linarith [ht.1, hh], by linarith [ht.2, hh]⟩).sub
      (hcont'.comp (by fun_prop : ContinuousOn (fun t => a + t) (Icc 0 h))
      fun t ht => ⟨by linarith [ht.1, hh], by linarith [ht.2, hh]⟩)).abs
  have hc_rhs : ContinuousOn (fun t => ∫ s in (a + t)..(a + t + h), |f'' s|) (uIcc (0 : ℝ) h) := by
    have hrew : ∀ t, (∫ s in (a + t)..(a + t + h), |f'' s|) =
        ∫ u in (0 : ℝ)..h, |f'' (a + t + u)| := fun t => by
      simpa [add_zero] using (intervalIntegral.integral_comp_add_left (fun s => |f'' s|) (a + t) (a := 0) (b := h)).symm
    simp_rw [hrew]
    rw [Set.uIcc_of_le hh.le]
    have hcont2 : ContinuousOn (fun p : ℝ × ℝ => |f'' (a + p.1 + p.2)|) (Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) h) := by
      refine (hcont''.comp (by fun_prop) ?_).abs
      intro p hp; exact ⟨by linarith [hp.1.1, hp.2.1], by linarith [hp.1.2, hp.2.2]⟩
    intro t ht
    -- Continuity of parametric integral on compact box via uniform continuity
    have huc : UniformContinuousOn (fun p : ℝ × ℝ => |f'' (a + p.1 + p.2)|) (Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) h) :=
      (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont2
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * h)) (by positivity)
    refine ⟨δ, hδ_pos, fun t' ht' hdist => ?_⟩
    rw [Real.dist_eq]
    have hi1 : IntervalIntegrable (fun u => |f'' (a + t' + u)|) volume 0 h := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hh.le]
      exact (hcont''.comp (continuousOn_const.add continuousOn_id)
        fun u hu => ⟨by dsimp; linarith [ht'.1, hu.1, hh], by dsimp; linarith [ht'.2, hu.2, hh]⟩).abs
    have hi2 : IntervalIntegrable (fun u => |f'' (a + t + u)|) volume 0 h := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hh.le]
      exact (hcont''.comp (continuousOn_const.add continuousOn_id)
        fun u hu => ⟨by dsimp; linarith [ht.1, hu.1, hh], by dsimp; linarith [ht.2, hu.2, hh]⟩).abs
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hle : |∫ u in (0 : ℝ)..h, (|f'' (a + t' + u)| - |f'' (a + t + u)|)| ≤
        ∫ u in (0 : ℝ)..h, (ε / (2 * h)) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hh.le).trans ?_
      refine intervalIntegral.integral_mono_on hh.le
        (hi1.sub hi2).abs intervalIntegrable_const fun u hu => ?_
      have hp1 : (t', u) ∈ Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) h := ⟨ht', hu⟩
      have hp2 : (t, u) ∈ Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) h := ⟨ht, hu⟩
      have hdp : dist (t', u) (t, u) < δ := by
        simpa [Prod.dist_eq, max_eq_left (dist_nonneg)] using hdist
      exact (hδ _ hp1 _ hp2 hdp).le
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    have hval : h * (ε / (2 * h)) = ε / 2 := by field_simp [hh.ne']
    linarith
  exact intervalIntegral.integral_mono_on hh.le hc_abs.intervalIntegrable
    hc_rhs.intervalIntegrable hinner

/-- Bound 1 (for the `y`-direction): `|f(y+h) - 2f(y) + f(y-h)| ≤ h * ∫ s in (y-h)..(y+h), |f'' s|`. -/
lemma abs_second_diff_le_h_mul {f f' f'' : ℝ → ℝ} {y h : ℝ} (hh : 0 < h)
    (hf : ∀ t ∈ Icc (y - h) (y + h), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (y - h) (y + h), HasDerivAt f' (f'' t) t)
    (hcont' : ContinuousOn f' (Icc (y - h) (y + h)))
    (hcont'' : ContinuousOn f'' (Icc (y - h) (y + h))) :
    |f (y + h) - 2 * f y + f (y - h)| ≤ h * ∫ s in (y - h)..(y + h), |f'' s| := by
  have heq : y - h + 2 * h = y + h := by ring
  have heq1 : y - h + h = y := by ring
  have h0 := abs_second_diff_le_iterated (a := y - h) hh
    (heq ▸ hf) (heq ▸ hf') (heq ▸ hcont') (heq ▸ hcont'')
  rw [heq, heq1] at h0
  refine h0.trans ?_
  have hsub : ∀ t ∈ Icc (0 : ℝ) h,
      ∫ s in (y - h + t)..(y - h + t + h), |f'' s| ≤ ∫ s in (y - h)..(y + h), |f'' s| := by
    intro t ht
    rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_mono_set
      ((hcont''.abs.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self)
      (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun s hs => ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩)
  have hle : ∫ t in (0 : ℝ)..h, (∫ s in (y - h + t)..(y - h + t + h), |f'' s|) ≤
      ∫ _ in (0 : ℝ)..h, (∫ s in (y - h)..(y + h), |f'' s|) := by
    refine intervalIntegral.integral_mono_on hh.le ?_ intervalIntegrable_const hsub
    have hrew : ∀ t, (∫ s in (y - h + t)..(y - h + t + h), |f'' s|) =
        ∫ u in (0 : ℝ)..h, |f'' (y - h + t + u)| := fun t => by
      simpa [add_zero] using (intervalIntegral.integral_comp_add_left (fun s => |f'' s|) (y - h + t) (a := 0) (b := h)).symm
    simp_rw [hrew]
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hh.le]
    have hcont2 : ContinuousOn (fun p : ℝ × ℝ => |f'' (y - h + p.1 + p.2)|) (Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) h) := by
      refine (hcont''.comp (by fun_prop) ?_).abs
      intro p hp; exact ⟨by linarith [hp.1.1, hp.2.1], by linarith [hp.1.2, hp.2.2]⟩
    have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hcont2
    intro t ht
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    rw [Metric.uniformContinuousOn_iff] at huc
    obtain ⟨δ, hδ_pos, hδ⟩ := huc (ε / (2 * h)) (by positivity)
    refine ⟨δ, hδ_pos, fun t' ht' hdist => ?_⟩
    rw [Real.dist_eq]
    have hi1 : IntervalIntegrable (fun u => |f'' (y - h + t' + u)|) volume 0 h := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hh.le]
      exact (hcont''.comp (continuousOn_const.add continuousOn_id)
        fun u hu => ⟨by dsimp; linarith [ht'.1, hu.1, hh], by dsimp; linarith [ht'.2, hu.2, hh]⟩).abs
    have hi2 : IntervalIntegrable (fun u => |f'' (y - h + t + u)|) volume 0 h := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hh.le]
      exact (hcont''.comp (continuousOn_const.add continuousOn_id)
        fun u hu => ⟨by dsimp; linarith [ht.1, hu.1, hh], by dsimp; linarith [ht.2, hu.2, hh]⟩).abs
    rw [← intervalIntegral.integral_sub hi1 hi2]
    have hbd : |∫ u in (0 : ℝ)..h, (|f'' (y - h + t' + u)| - |f'' (y - h + t + u)|)| ≤
        ∫ u in (0 : ℝ)..h, (ε / (2 * h)) := by
      refine (intervalIntegral.abs_integral_le_integral_abs hh.le).trans ?_
      refine intervalIntegral.integral_mono_on hh.le (hi1.sub hi2).abs intervalIntegrable_const fun u hu => ?_
      have hdp : dist (t', u) (t, u) < δ := by simpa [Prod.dist_eq, max_eq_left (dist_nonneg)] using hdist
      exact (hδ _ ⟨ht', hu⟩ _ ⟨ht, hu⟩ hdp).le
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hbd
    have hval : h * (ε / (2 * h)) = ε / 2 := by field_simp [hh.ne']
    linarith
  simpa [intervalIntegral.integral_const, sub_zero, smul_eq_mul] using hle

/-- Bound 2 (for the `x`-direction): `|f(0) - 2f(h) + f(2h)| ≤ ∫ s in 0..(2h), s * |f'' s|`. -/
lemma abs_second_diff_zero_le {f f' f'' : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (hf : ∀ t ∈ Icc (0 : ℝ) (2 * h), HasDerivAt f (f' t) t)
    (hf' : ∀ t ∈ Icc (0 : ℝ) (2 * h), HasDerivAt f' (f'' t) t)
    (hcont' : ContinuousOn f' (Icc (0 : ℝ) (2 * h)))
    (hcont'' : ContinuousOn f'' (Icc (0 : ℝ) (2 * h))) :
    |f 0 - 2 * f h + f (2 * h)| ≤ ∫ s in (0 : ℝ)..(2 * h), s * |f'' s| := by
  have h0 := abs_second_diff_le_iterated (a := 0) hh
    (by simpa using hf) (by simpa using hf') (by simpa using hcont') (by simpa using hcont'')
  have hcomm : f 0 - 2 * f h + f (2 * h) = f (0 + 2 * h) - 2 * f (0 + h) + f 0 := by simp only [zero_add]; ring
  rw [hcomm]
  refine h0.trans ?_
  -- Swap integrals via lintegral (ENNReal) or Bochner Fubini on [0, h] × [0, 2h]
  have hint_ind : IntegrableOn (fun p : ℝ × ℝ => if p.1 ≤ p.2 ∧ p.2 ≤ p.1 + h then |f'' p.2| else 0)
      (Ioc (0 : ℝ) h ×ˢ Ioc (0 : ℝ) (2 * h)) (volume.prod volume) := by
    have hcont_snd : ContinuousOn (fun p : ℝ × ℝ => |f'' p.2|) (Icc (0 : ℝ) h ×ˢ Icc (0 : ℝ) (2 * h)) :=
      (hcont''.comp continuousOn_snd fun p hp => hp.2).abs
    have hint_box : IntegrableOn (fun p : ℝ × ℝ => |f'' p.2|) (Ioc (0 : ℝ) h ×ˢ Ioc (0 : ℝ) (2 * h)) (volume.prod volume) :=
      (hcont_snd.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hmeas_set : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ p.1 + h} :=
      (measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
    refine hint_box.mono' (hint_box.aestronglyMeasurable.indicator hmeas_set |>.congr (Eventually.of_forall fun p => ?_))
      (Eventually.of_forall fun p => ?_)
    · by_cases hp : p.1 ≤ p.2 ∧ p.2 ≤ p.1 + h <;> simp [Set.indicator, hp]
    · by_cases hp : p.1 ≤ p.2 ∧ p.2 ≤ p.1 + h <;> simp [hp]
  have hlhs : (∫ t in (0 : ℝ)..h, ∫ s in (0 + t)..(0 + t + h), |f'' s|) =
      ∫ t in Ioc (0 : ℝ) h, ∫ s in Ioc (0 : ℝ) (2 * h),
        (if t ≤ s ∧ s ≤ t + h then |f'' s| else 0) := by
    rw [intervalIntegral.integral_of_le hh.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
    rw [zero_add, intervalIntegral.integral_of_le (by linarith)]
    have hsub : Ioc t (t + h) ⊆ Ioc (0 : ℝ) (2 * h) := fun s hs => ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    rw [← Set.inter_eq_right.mpr hsub, ← setIntegral_indicator measurableSet_Ioc]
    have heq_ind : (fun s => (Ioc t (t + h)).indicator (fun s => |f'' s|) s) =ᵐ[volume.restrict (Ioc (0 : ℝ) (2 * h))]
        (fun s => if t ≤ s ∧ s ≤ t + h then |f'' s| else 0) := by
      have hne : ∀ᵐ s ∂volume.restrict (Ioc (0 : ℝ) (2 * h)), s ≠ t := by
        rw [ae_restrict_iff' measurableSet_Ioc]
        filter_upwards [ae_iff.mpr (show volume {s : ℝ | ¬s ≠ t} = 0 by simp)] with s hs _
        exact hs
      filter_upwards [hne] with s hst
      by_cases h1 : t < s
      · by_cases h2 : s ≤ t + h
        · simp [Set.indicator, h1, h2, h1.le]
        · simp [Set.indicator, h1, h2]
      · have hle : s < t := lt_of_le_of_ne (not_lt.mp h1) hst
        simp [Set.indicator, h1, not_le.mpr hle]
    exact integral_congr_ae heq_ind
  rw [hlhs]
  have hswap : (∫ t in Ioc (0 : ℝ) h, ∫ s in Ioc (0 : ℝ) (2 * h),
        (if t ≤ s ∧ s ≤ t + h then |f'' s| else 0)) =
      ∫ s in Ioc (0 : ℝ) (2 * h), ∫ t in Ioc (0 : ℝ) h,
        (if t ≤ s ∧ s ≤ t + h then |f'' s| else 0) := by
    have hint_prod : Integrable (Function.uncurry fun t s => if t ≤ s ∧ s ≤ t + h then |f'' s| else 0)
        ((volume.restrict (Ioc (0 : ℝ) h)).prod (volume.restrict (Ioc (0 : ℝ) (2 * h)))) := by
      rw [Measure.prod_restrict]; exact hint_ind
    exact MeasureTheory.integral_integral_swap hint_prod
  rw [hswap, intervalIntegral.integral_of_le (by linarith)]
  refine setIntegral_mono_on ?_ ?_ measurableSet_Ioc fun s hs => ?_
  · have hint_prod : Integrable (Function.uncurry fun t s => if t ≤ s ∧ s ≤ t + h then |f'' s| else 0)
        ((volume.restrict (Ioc (0 : ℝ) h)).prod (volume.restrict (Ioc (0 : ℝ) (2 * h)))) := by
      rw [Measure.prod_restrict]; exact hint_ind
    exact hint_prod.integral_prod_right
  · exact ((continuousOn_id.mul hcont''.abs).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  · have hle_ind : ∀ t ∈ Ioc (0 : ℝ) h,
        (if t ≤ s ∧ s ≤ t + h then |f'' s| else 0) ≤
        (Ioc (0 : ℝ) s).indicator (fun _ => |f'' s|) t := by
      intro t ht
      by_cases hc : t ≤ s ∧ s ≤ t + h
      · rw [if_pos hc, Set.indicator_of_mem (show t ∈ Ioc (0 : ℝ) s from ⟨ht.1, hc.1⟩)]
      · rw [if_neg hc]; exact Set.indicator_nonneg (fun _ _ => abs_nonneg _) t
    have hint_l : IntegrableOn (fun t => if t ≤ s ∧ s ≤ t + h then |f'' s| else 0) (Ioc (0 : ℝ) h) volume := by
      have hm : MeasurableSet {t : ℝ | t ≤ s ∧ s ≤ t + h} :=
        (measurableSet_le measurable_id measurable_const).inter
          (measurableSet_le measurable_const (measurable_id.add measurable_const))
      refine (integrableOn_const (by simp) : IntegrableOn (fun _ => |f'' s|) (Ioc (0 : ℝ) h) volume).mono' ?_ ?_
      · exact ((aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ => |f'' s|) _).indicator hm).congr
          (Eventually.of_forall fun t => by by_cases ht : t ≤ s ∧ s ≤ t + h <;> simp [Set.indicator, ht])
      · exact Eventually.of_forall fun t => by by_cases ht : t ≤ s ∧ s ≤ t + h <;> simp [ht]
    have hint_r : IntegrableOn ((Ioc (0 : ℝ) s).indicator (fun _ => |f'' s|)) (Ioc (0 : ℝ) h) volume :=
      (integrableOn_const (by simp)).indicator measurableSet_Ioc
    calc ∫ t in Ioc (0 : ℝ) h, (if t ≤ s ∧ s ≤ t + h then |f'' s| else 0)
        ≤ ∫ t in Ioc (0 : ℝ) h, (Ioc (0 : ℝ) s).indicator (fun _ => |f'' s|) t :=
          setIntegral_mono_on hint_l hint_r measurableSet_Ioc hle_ind
      _ = ∫ t in Ioc (0 : ℝ) h ∩ Ioc (0 : ℝ) s, |f'' s| :=
          setIntegral_indicator measurableSet_Ioc
      _ ≤ ∫ t in Ioc (0 : ℝ) s, |f'' s| :=
          setIntegral_mono_set (integrableOn_const (by simp))
            (Eventually.of_forall fun _ => abs_nonneg _)
            (Eventually.of_forall fun _ ht => ht.2)
      _ = s * |f'' s| := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hs.1.le, sub_zero]

/-- Smooth direct trace inequality on the half-plane:
`∫⁻ h > 0, (∫⁻ y, ‖w(0, y+h) - 2 w(0, y) + w(0, y-h)‖ₑ) / h^2 ≤ 8 * ∫⁻_Ω ‖w_xx‖ₑ + 5 * ∫⁻_Ω ‖w_yy‖ₑ`. -/
lemma smooth_direct_trace_bound {w w_x w_y w_xx w_yy : ℝ × ℝ → ℝ}
    (hx1 : ∀ y, ∀ x ≥ 0, HasDerivAt (fun t => w (t, y)) (w_x (x, y)) x)
    (hx2 : ∀ y, ∀ x ≥ 0, HasDerivAt (fun t => w_x (t, y)) (w_xx (x, y)) x)
    (hy1 : ∀ x > 0, ∀ y, HasDerivAt (fun t => w (x, t)) (w_y (x, y)) y)
    (hy2 : ∀ x > 0, ∀ y, HasDerivAt (fun t => w_y (x, t)) (w_yy (x, y)) y)
    (hcx1 : ∀ y, ContinuousOn (fun x => w_x (x, y)) (Ici 0))
    (hcx2 : Continuous w_xx)
    (hcy1 : ∀ x > 0, Continuous (fun y => w_y (x, y)))
    (hcy2 : Continuous w_yy)
    (hcw : Continuous w) :
    ∫⁻ h in Ioi (0 : ℝ),
      (∫⁻ y : ℝ, ‖w (0, y + h) - 2 * w (0, y) + w (0, y - h)‖ₑ) / ENNReal.ofReal (h ^ 2) ≤
      8 * (∫⁻ p in halfPlane, ‖w_xx p‖ₑ) + 5 * (∫⁻ p in halfPlane, ‖w_yy p‖ₑ) := by
  -- For each h > 0, split Δ_{y,h}^2 w(0, y) = Δ_{y,h}^2 (w(0,·) - 2 w(h,·) + w(2h,·)) + 2 Δ_{y,h}^2 w(h,·) - Δ_{y,h}^2 w(2h,·)
  have hstep : ∀ h ∈ Ioi (0 : ℝ),
      (∫⁻ y : ℝ, ‖w (0, y + h) - 2 * w (0, y) + w (0, y - h)‖ₑ) / ENNReal.ofReal (h ^ 2) ≤
      4 * ((∫⁻ y : ℝ, ∫⁻ s in Ioc (0 : ℝ) (2 * h), ENNReal.ofReal (s * |w_xx (s, y)|)) / ENNReal.ofReal (h ^ 2)) +
      4 * (∫⁻ y : ℝ, ‖w_yy (h, y)‖ₑ) +
      2 * (∫⁻ y : ℝ, ‖w_yy (2 * h, y)‖ₑ) := by
    intro h hh
    have hh0 : 0 < h := hh
    -- Define D(y) := w(0, y) - 2 w(h, y) + w(2h, y)
    let D : ℝ → ℝ := fun y => w (0, y) - 2 * w (h, y) + w (2 * h, y)
    let A : ℝ → ℝ := fun y => w (h, y + h) - 2 * w (h, y) + w (h, y - h)
    let B : ℝ → ℝ := fun y => w (2 * h, y + h) - 2 * w (2 * h, y) + w (2 * h, y - h)
    have hpt : ∀ y : ℝ,
        ‖w (0, y + h) - 2 * w (0, y) + w (0, y - h)‖ₑ ≤
        ‖D (y + h)‖ₑ + 2 * ‖D y‖ₑ + ‖D (y - h)‖ₑ + 2 * ‖A y‖ₑ + ‖B y‖ₑ := by
      intro y
      have hid : w (0, y + h) - 2 * w (0, y) + w (0, y - h) =
          D (y + h) - 2 * D y + D (y - h) + 2 * A y - B y := by
        simp only [D, A, B]; ring
      rw [hid]
      have h1 : |D (y + h) - 2 * D y + D (y - h) + 2 * A y - B y| ≤
          |D (y + h)| + 2 * |D y| + |D (y - h)| + 2 * |A y| + |B y| := by
        have h1' := abs_add_le (D (y + h) - 2 * D y + D (y - h) + 2 * A y) (-B y)
        have h2' := abs_add_le (D (y + h) - 2 * D y + D (y - h)) (2 * A y)
        have h3' := abs_add_le (D (y + h) - 2 * D y) (D (y - h))
        have h4' := abs_add_le (D (y + h)) (-(2 * D y))
        have ha1 : D (y + h) - 2 * D y + D (y - h) + 2 * A y - B y =
            D (y + h) - 2 * D y + D (y - h) + 2 * A y + -B y := by ring
        have ha2 : D (y + h) + -(2 * D y) = D (y + h) - 2 * D y := by ring
        rw [ha1]
        rw [abs_neg] at h1'
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2'
        rw [ha2, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h4'
        linarith
      calc ‖D (y + h) - 2 * D y + D (y - h) + 2 * A y - B y‖ₑ
          = ENNReal.ofReal |D (y + h) - 2 * D y + D (y - h) + 2 * A y - B y| := by
              rw [← ofReal_norm, Real.norm_eq_abs]
        _ ≤ ENNReal.ofReal (|D (y + h)| + 2 * |D y| + |D (y - h)| + 2 * |A y| + |B y|) :=
              ENNReal.ofReal_le_ofReal h1
        _ = ‖D (y + h)‖ₑ + 2 * ‖D y‖ₑ + ‖D (y - h)‖ₑ + 2 * ‖A y‖ₑ + ‖B y‖ₑ := by
              rw [ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.ofReal_add (by positivity) (by positivity),
                  ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
                  ENNReal.ofReal_ofNat]
              simp only [← ofReal_norm, Real.norm_eq_abs]
    have hD_bd : ∀ y : ℝ, ‖D y‖ₑ ≤ ∫⁻ s in Ioc (0 : ℝ) (2 * h), ENNReal.ofReal (s * |w_xx (s, y)|) := by
      intro y
      have hbd := abs_second_diff_zero_le hh0
        (fun t ht => hx1 y t ht.1) (fun t ht => hx2 y t ht.1)
        ((hcx1 y).mono fun t ht => ht.1)
        (hcx2.comp (continuous_id.prodMk continuous_const)).continuousOn
      calc ‖D y‖ₑ = ENNReal.ofReal |D y| := by rw [← ofReal_norm, Real.norm_eq_abs]
        _ ≤ ENNReal.ofReal (∫ s in (0 : ℝ)..(2 * h), s * |w_xx (s, y)|) :=
              ENNReal.ofReal_le_ofReal hbd
        _ = ∫⁻ s in Ioc (0 : ℝ) (2 * h), ENNReal.ofReal (s * |w_xx (s, y)|) := by
              rw [intervalIntegral.integral_of_le (by linarith)]
              have hc : Continuous (fun s => s * |w_xx (s, y)|) :=
                continuous_id.mul (hcx2.comp (continuous_id.prodMk continuous_const)).abs
              exact ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc
                (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs => mul_nonneg hs.1.le (abs_nonneg _))
    have hD_int : ∫⁻ y : ℝ, ‖D y‖ₑ ≤
        ∫⁻ y : ℝ, ∫⁻ s in Ioc (0 : ℝ) (2 * h), ENNReal.ofReal (s * |w_xx (s, y)|) :=
      lintegral_mono hD_bd
    have hD_shift : ∀ c : ℝ, ∫⁻ y : ℝ, ‖D (y + c)‖ₑ = ∫⁻ y : ℝ, ‖D y‖ₑ := fun c =>
      lintegral_add_right_eq_self (fun y => ‖D y‖ₑ) c
    -- Bound ∫⁻ y, ‖A y‖ₑ ≤ 2 h^2 ∫⁻ y, ‖w_yy (h, y)‖ₑ and same for B
    have hAB_aux : ∀ x : ℝ, 0 < x →
        ∫⁻ y : ℝ, ‖w (x, y + h) - 2 * w (x, y) + w (x, y - h)‖ₑ ≤
        ENNReal.ofReal (2 * h ^ 2) * ∫⁻ s : ℝ, ‖w_yy (x, s)‖ₑ := by
      intro x hx0
      have hpt_y : ∀ y : ℝ, ‖w (x, y + h) - 2 * w (x, y) + w (x, y - h)‖ₑ ≤
          ENNReal.ofReal h * ∫⁻ s in Ioc (y - h) (y + h), ‖w_yy (x, s)‖ₑ := by
        intro y
        have hbd := abs_second_diff_le_h_mul (y := y) hh0
          (fun t _ => hy1 x hx0 t) (fun t _ => hy2 x hx0 t)
          (hcy1 x hx0).continuousOn
          (hcy2.comp (continuous_const.prodMk continuous_id)).continuousOn
        calc ‖w (x, y + h) - 2 * w (x, y) + w (x, y - h)‖ₑ
            = ENNReal.ofReal |w (x, y + h) - 2 * w (x, y) + w (x, y - h)| := by
                rw [← ofReal_norm, Real.norm_eq_abs]
          _ ≤ ENNReal.ofReal (h * ∫ s in (y - h)..(y + h), |w_yy (x, s)|) :=
                ENNReal.ofReal_le_ofReal hbd
          _ = ENNReal.ofReal h * ENNReal.ofReal (∫ s in (y - h)..(y + h), |w_yy (x, s)|) :=
                ENNReal.ofReal_mul hh0.le
          _ = ENNReal.ofReal h * ∫⁻ s in Ioc (y - h) (y + h), ‖w_yy (x, s)‖ₑ := by
                congr 1
                rw [intervalIntegral.integral_of_le (by linarith)]
                have hc : Continuous (fun s => |w_yy (x, s)|) :=
                  (hcy2.comp (continuous_const.prodMk continuous_id)).abs
                rw [ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Ioc
                  (Eventually.of_forall fun _ => abs_nonneg _)]
                congr 1; ext s; rw [← ofReal_norm, Real.norm_eq_abs]
      calc ∫⁻ y : ℝ, ‖w (x, y + h) - 2 * w (x, y) + w (x, y - h)‖ₑ
          ≤ ∫⁻ y : ℝ, ENNReal.ofReal h * ∫⁻ s in Ioc (y - h) (y + h), ‖w_yy (x, s)‖ₑ :=
              lintegral_mono hpt_y
        _ = ENNReal.ofReal h * ∫⁻ y : ℝ, ∫⁻ s in Ioc (y - h) (y + h), ‖w_yy (x, s)‖ₑ :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ = ENNReal.ofReal h * ∫⁻ y : ℝ, ∫⁻ u in Ioc (-h) h, ‖w_yy (x, y + u)‖ₑ := by
              congr 1; congr 1; ext y
              rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc]
              rw [← lintegral_add_left_eq_self (fun s => (Ioc (y - h) (y + h)).indicator (fun s => ‖w_yy (x, s)‖ₑ) s) y]
              congr 1; ext u
              by_cases hu : u ∈ Ioc (-h) h
              · have hyu : y + u ∈ Ioc (y - h) (y + h) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
                simp [Set.indicator, hu, hyu]
              · have hyu : y + u ∉ Ioc (y - h) (y + h) := fun h' => hu ⟨by linarith [h'.1], by linarith [h'.2]⟩
                simp [Set.indicator, hu, hyu]
        _ = ENNReal.ofReal h * ∫⁻ u in Ioc (-h) h, ∫⁻ y : ℝ, ‖w_yy (x, y + u)‖ₑ := by
              congr 1
              have hm : Measurable (fun p : ℝ × ℝ => ‖w_yy (x, p.1 + p.2)‖ₑ) :=
                (hcy2.comp (continuous_const.prodMk (continuous_fst.add continuous_snd))).measurable.enorm
              exact lintegral_lintegral_swap hm.aemeasurable
        _ = ENNReal.ofReal h * ∫⁻ _ in Ioc (-h) h, ∫⁻ y : ℝ, ‖w_yy (x, y)‖ₑ := by
              congr 1; refine setLIntegral_congr_fun measurableSet_Ioc fun u _ => ?_
              exact lintegral_add_right_eq_self (fun y => ‖w_yy (x, y)‖ₑ) u
        _ = ENNReal.ofReal (2 * h ^ 2) * ∫⁻ y : ℝ, ‖w_yy (x, y)‖ₑ := by
              rw [setLIntegral_const, Real.volume_Ioc, show h - -h = 2 * h by ring,
                mul_comm _ (ENNReal.ofReal (2 * h)), ← mul_assoc,
                ← ENNReal.ofReal_mul hh0.le]
              congr 2; ring
    have hA_int : ∫⁻ y : ℝ, ‖A y‖ₑ ≤ ENNReal.ofReal (2 * h ^ 2) * ∫⁻ y : ℝ, ‖w_yy (h, y)‖ₑ :=
      hAB_aux h hh0
    have hB_int : ∫⁻ y : ℝ, ‖B y‖ₑ ≤ ENNReal.ofReal (2 * h ^ 2) * ∫⁻ y : ℝ, ‖w_yy (2 * h, y)‖ₑ :=
      hAB_aux (2 * h) (by linarith)
    have hD_cont : Continuous D :=
      ((hcw.comp (continuous_const.prodMk continuous_id)).sub
        ((hcw.comp (continuous_const.prodMk continuous_id)).const_mul 2)).add
        (hcw.comp (continuous_const.prodMk continuous_id))
    have hA_cont : Continuous A :=
      ((hcw.comp (continuous_const.prodMk (continuous_id.add continuous_const))).sub
        ((hcw.comp (continuous_const.prodMk continuous_id)).const_mul 2)).add
        (hcw.comp (continuous_const.prodMk (continuous_id.sub continuous_const)))
    have hB_cont : Continuous B :=
      ((hcw.comp (continuous_const.prodMk (continuous_id.add continuous_const))).sub
        ((hcw.comp (continuous_const.prodMk continuous_id)).const_mul 2)).add
        (hcw.comp (continuous_const.prodMk (continuous_id.sub continuous_const)))
    have hmD : Measurable (fun y => ‖D y‖ₑ) := hD_cont.measurable.enorm
    have hmDp : Measurable (fun y => ‖D (y + h)‖ₑ) :=
      (hD_cont.comp (continuous_id.add continuous_const)).measurable.enorm
    have hmDm : Measurable (fun y => ‖D (y - h)‖ₑ) :=
      (hD_cont.comp (continuous_id.sub continuous_const)).measurable.enorm
    have hmA : Measurable (fun y => ‖A y‖ₑ) := hA_cont.measurable.enorm
    have hmB : Measurable (fun y => ‖B y‖ₑ) := hB_cont.measurable.enorm
    have hsum : ∫⁻ y : ℝ, ‖w (0, y + h) - 2 * w (0, y) + w (0, y - h)‖ₑ ≤
        4 * (∫⁻ y : ℝ, ∫⁻ s in Ioc (0 : ℝ) (2 * h), ENNReal.ofReal (s * |w_xx (s, y)|)) +
        ENNReal.ofReal (h ^ 2) * (4 * ∫⁻ y : ℝ, ‖w_yy (h, y)‖ₑ) +
        ENNReal.ofReal (h ^ 2) * (2 * ∫⁻ y : ℝ, ‖w_yy (2 * h, y)‖ₑ) := by
      have h1 : ∫⁻ y : ℝ, ‖w (0, y + h) - 2 * w (0, y) + w (0, y - h)‖ₑ ≤
          (∫⁻ y : ℝ, ‖D (y + h)‖ₑ) + 2 * (∫⁻ y : ℝ, ‖D y‖ₑ) + (∫⁻ y : ℝ, ‖D (y - h)‖ₑ) +
          2 * (∫⁻ y : ℝ, ‖A y‖ₑ) + (∫⁻ y : ℝ, ‖B y‖ₑ) := by
        calc ∫⁻ y : ℝ, ‖w (0, y + h) - 2 * w (0, y) + w (0, y - h)‖ₑ
            ≤ ∫⁻ y : ℝ, (‖D (y + h)‖ₑ + 2 * ‖D y‖ₑ + ‖D (y - h)‖ₑ + 2 * ‖A y‖ₑ + ‖B y‖ₑ) :=
                lintegral_mono hpt
          _ = _ := by
                rw [lintegral_add_right _ hmB,
                    lintegral_add_right _ (hmA.const_mul 2),
                    lintegral_add_right _ hmDm,
                    lintegral_add_right _ (hmD.const_mul 2),
                    lintegral_const_mul 2 hmD, lintegral_const_mul 2 hmA]
      have hDm : ∫⁻ y : ℝ, ‖D (y - h)‖ₑ = ∫⁻ y : ℝ, ‖D y‖ₑ := by
        simpa [sub_eq_add_neg] using hD_shift (-h)
      rw [hD_shift h, hDm] at h1
      have h4D : (∫⁻ y : ℝ, ‖D y‖ₑ) + 2 * (∫⁻ y : ℝ, ‖D y‖ₑ) + (∫⁻ y : ℝ, ‖D y‖ₑ) =
          4 * (∫⁻ y : ℝ, ‖D y‖ₑ) := by ring
      rw [h4D] at h1
      have h2A : 2 * (∫⁻ y : ℝ, ‖A y‖ₑ) ≤ ENNReal.ofReal (h ^ 2) * (4 * ∫⁻ y : ℝ, ‖w_yy (h, y)‖ₑ) := by
        calc 2 * (∫⁻ y : ℝ, ‖A y‖ₑ)
            ≤ 2 * (ENNReal.ofReal (2 * h ^ 2) * ∫⁻ y : ℝ, ‖w_yy (h, y)‖ₑ) :=
                mul_le_mul' le_rfl hA_int
          _ = ENNReal.ofReal (h ^ 2) * (4 * ∫⁻ y : ℝ, ‖w_yy (h, y)‖ₑ) := by
                rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
                ring
      have h1B : ∫⁻ y : ℝ, ‖B y‖ₑ ≤ ENNReal.ofReal (h ^ 2) * (2 * ∫⁻ y : ℝ, ‖w_yy (2 * h, y)‖ₑ) := by
        calc ∫⁻ y : ℝ, ‖B y‖ₑ
            ≤ ENNReal.ofReal (2 * h ^ 2) * ∫⁻ y : ℝ, ‖w_yy (2 * h, y)‖ₑ := hB_int
          _ = ENNReal.ofReal (h ^ 2) * (2 * ∫⁻ y : ℝ, ‖w_yy (2 * h, y)‖ₑ) := by
                rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
                ring
      calc ∫⁻ y : ℝ, ‖w (0, y + h) - 2 * w (0, y) + w (0, y - h)‖ₑ
          ≤ 4 * (∫⁻ y : ℝ, ‖D y‖ₑ) + 2 * (∫⁻ y : ℝ, ‖A y‖ₑ) + (∫⁻ y : ℝ, ‖B y‖ₑ) := h1
        _ ≤ 4 * (∫⁻ y : ℝ, ∫⁻ s in Ioc (0 : ℝ) (2 * h), ENNReal.ofReal (s * |w_xx (s, y)|)) +
            ENNReal.ofReal (h ^ 2) * (4 * ∫⁻ y : ℝ, ‖w_yy (h, y)‖ₑ) +
            ENNReal.ofReal (h ^ 2) * (2 * ∫⁻ y : ℝ, ‖w_yy (2 * h, y)‖ₑ) :=
            add_le_add (add_le_add (mul_le_mul' le_rfl hD_int) h2A) h1B
    have hh2_pos : ENNReal.ofReal (h ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hh0)).ne'
    have hh2_top : ENNReal.ofReal (h ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [ENNReal.div_le_iff_le_mul (Or.inl hh2_pos) (Or.inl hh2_top)]
    refine hsum.trans_eq ?_
    rw [add_mul, add_mul, mul_assoc, ENNReal.div_mul_cancel hh2_pos hh2_top]
    ring
  -- Integrate hstep over h ∈ Ioi 0
  have hI1 : ∫⁻ h in Ioi (0 : ℝ),
      (∫⁻ y : ℝ, ∫⁻ s in Ioc (0 : ℝ) (2 * h), ENNReal.ofReal (s * |w_xx (s, y)|)) / ENNReal.ofReal (h ^ 2) ≤
      2 * ∫⁻ p in halfPlane, ‖w_xx p‖ₑ := by
    have hswap1 : ∀ h ∈ Ioi (0 : ℝ),
        (∫⁻ y : ℝ, ∫⁻ s in Ioc (0 : ℝ) (2 * h), ENNReal.ofReal (s * |w_xx (s, y)|)) / ENNReal.ofReal (h ^ 2) =
        ∫⁻ p in halfPlane,
          (if p.1 ≤ 2 * h then ENNReal.ofReal (p.1 * |w_xx p|) / ENNReal.ofReal (h ^ 2) else 0) := by
      intro h hh
      have hh2_inv : (ENNReal.ofReal (h ^ 2))⁻¹ ≠ ⊤ :=
        ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hh)).ne'
      have hhp : (∫⁻ p in halfPlane,
            if p.1 ≤ 2 * h then ENNReal.ofReal (p.1 * |w_xx p|) / ENNReal.ofReal (h ^ 2) else 0) =
          ∫⁻ y : ℝ, ∫⁻ s in Ioi (0 : ℝ),
            if s ≤ 2 * h then ENNReal.ofReal (s * |w_xx (s, y)|) / ENNReal.ofReal (h ^ 2) else 0 := by
        have hm : Measurable (fun p : ℝ × ℝ =>
            if p.1 ≤ 2 * h then ENNReal.ofReal (p.1 * |w_xx p|) / ENNReal.ofReal (h ^ 2) else 0) := by
          refine Measurable.ite (measurableSet_le measurable_fst measurable_const) ?_ measurable_const
          exact (ENNReal.measurable_ofReal.comp (measurable_fst.mul (continuous_abs.measurable.comp hcx2.measurable))).div_const _
        rw [halfPlane, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        rw [lintegral_prod_symm _ hm.aemeasurable]
      rw [hhp, div_eq_mul_inv, ← lintegral_mul_const' _ _ hh2_inv]
      congr 1; ext y
      rw [← lintegral_mul_const' _ _ hh2_inv]
      simp_rw [← div_eq_mul_inv]
      have heq_on : ∀ s ∈ Ioi (0 : ℝ),
          (if s ≤ 2 * h then ENNReal.ofReal (s * |w_xx (s, y)|) / ENNReal.ofReal (h ^ 2) else 0) =
          (Ioc (0 : ℝ) (2 * h)).indicator (fun s => ENNReal.ofReal (s * |w_xx (s, y)|) / ENNReal.ofReal (h ^ 2)) s := by
        intro s hs
        by_cases hs2 : s ≤ 2 * h
        · simp [Set.indicator, hs.out, hs2]
        · simp [Set.indicator, hs2]
      rw [setLIntegral_congr_fun measurableSet_Ioi heq_on,
          lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
    rw [setLIntegral_congr_fun measurableSet_Ioi hswap1]
    have hm_hp : Measurable (fun q : ℝ × (ℝ × ℝ) =>
        if q.2.1 ≤ 2 * q.1 then ENNReal.ofReal (q.2.1 * |w_xx q.2|) / ENNReal.ofReal (q.1 ^ 2) else 0) := by
      refine Measurable.ite (measurableSet_le (measurable_fst.comp measurable_snd) (measurable_const.mul measurable_fst)) ?_ measurable_const
      exact (ENNReal.measurable_ofReal.comp ((measurable_fst.comp measurable_snd).mul (continuous_abs.measurable.comp (hcx2.measurable.comp measurable_snd)))).div
        (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const 2))
    rw [lintegral_lintegral_swap hm_hp.aemeasurable]
    have hinner : ∀ p ∈ halfPlane,
        (∫⁻ h in Ioi (0 : ℝ),
          if p.1 ≤ 2 * h then ENNReal.ofReal (p.1 * |w_xx p|) / ENNReal.ofReal (h ^ 2) else 0) ≤
        2 * ‖w_xx p‖ₑ := by
      intro p hp
      have hp0 : 0 < p.1 := hp.1
      have heq_h : ∀ h ∈ Ioi (0 : ℝ),
          (if p.1 ≤ 2 * h then ENNReal.ofReal (p.1 * |w_xx p|) / ENNReal.ofReal (h ^ 2) else 0) =
          (Ici (p.1 / 2)).indicator (fun h => ENNReal.ofReal (p.1 * |w_xx p|) * ENNReal.ofReal (1 / h ^ 2)) h := by
        intro h hh
        have hh0 : 0 < h := hh
        by_cases hle : p.1 ≤ 2 * h
        · have hmem : h ∈ Ici (p.1 / 2) := by show p.1 / 2 ≤ h; linarith
          rw [if_pos hle, Set.indicator_of_mem hmem, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hh0), one_div]
        · have hmem : h ∉ Ici (p.1 / 2) := fun h' => hle (by linarith [show p.1 / 2 ≤ h from h'])
          rw [if_neg hle, Set.indicator_of_notMem hmem]
      rw [setLIntegral_congr_fun measurableSet_Ioi heq_h,
          lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
          Set.inter_eq_left.mpr (show Ici (p.1 / 2) ⊆ Ioi (0 : ℝ) from fun h (hh : p.1 / 2 ≤ h) => show 0 < h by linarith),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      -- Compute ∫⁻ h in Ici (p.1 / 2), ENNReal.ofReal (1 / h ^ 2) ≤ ENNReal.ofReal (2 / p.1)
      have hint_inv : ∫⁻ h in Ici (p.1 / 2), ENNReal.ofReal (1 / h ^ 2) ≤ ENNReal.ofReal (2 / p.1) := by
        have hmon : ∫⁻ h in Ici (p.1 / 2), ENNReal.ofReal (1 / h ^ 2) =
            ⨆ n : ℕ, ∫⁻ h in Ioc (p.1 / 2) (p.1 / 2 + (n : ℝ) + 1), ENNReal.ofReal (1 / h ^ 2) := by
          rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
          simp_rw [← lintegral_indicator measurableSet_Ioc]
          rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_iSup]
          · congr 1; ext x
            by_cases hx : x ∈ Ioi (p.1 / 2)
            · rw [Set.indicator_of_mem hx]
              obtain ⟨n, hn⟩ := exists_nat_gt (x - p.1 / 2)
              refine le_antisymm (le_iSup_of_le n ?_) (iSup_le fun k => ?_)
              · rw [Set.indicator_of_mem (show x ∈ Ioc (p.1 / 2) (p.1 / 2 + (n : ℝ) + 1) from ⟨hx, by linarith⟩)]
              · by_cases hk : x ≤ p.1 / 2 + (k : ℝ) + 1
                · rw [Set.indicator_of_mem (show x ∈ Ioc (p.1 / 2) (p.1 / 2 + (k : ℝ) + 1) from ⟨hx, hk⟩)]
                · rw [Set.indicator_of_notMem (fun h => hk h.2)]; exact bot_le
            · rw [Set.indicator_of_notMem hx]
              exact le_antisymm bot_le (iSup_le fun k => by
                rw [Set.indicator_of_notMem (fun h => hx h.1)])
          · intro n; exact (ENNReal.measurable_ofReal.comp (measurable_const.div (measurable_id.pow_const 2))).indicator measurableSet_Ioc
          · intro m n hmn x
            dsimp only
            by_cases hx : x ∈ Ioc (p.1 / 2) (p.1 / 2 + (m : ℝ) + 1)
            · have hcast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
              rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ Ioc (p.1 / 2) (p.1 / 2 + (n : ℝ) + 1) from ⟨hx.1, by linarith [hx.2]⟩)]
            · rw [Set.indicator_of_notMem hx]; exact bot_le
        rw [hmon]
        refine iSup_le fun n => ?_
        set b := p.1 / 2 + (n : ℝ) + 1 with hb_def
        have ha0 : 0 < p.1 / 2 := by linarith
        have hab : p.1 / 2 ≤ b := by linarith [hb_def, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
        have hcont : ContinuousOn (fun h : ℝ => 1 / h ^ 2) (uIcc (p.1 / 2) b) := by
          rw [Set.uIcc_of_le hab]
          exact continuousOn_const.div (continuousOn_pow 2) fun h hh => pow_ne_zero 2 (lt_of_lt_of_le ha0 hh.1).ne'
        have hderiv : ∀ h ∈ uIcc (p.1 / 2) b, HasDerivAt (fun t : ℝ => -(1 / t)) (1 / h ^ 2) h := by
          intro h hh
          rw [Set.uIcc_of_le hab] at hh
          have hh0 : h ≠ 0 := (lt_of_lt_of_le ha0 hh.1).ne'
          exact (((hasDerivAt_const h (1 : ℝ)).div (hasDerivAt_id h) hh0).neg).congr_deriv (by simp only [id_eq]; field_simp [hh0]; ring)
        have hb0 : 0 < b := by linarith [hb_def, show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
        have hval : ∫ h in (p.1 / 2)..b, 1 / h ^ 2 = 2 / p.1 - 1 / b := by
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
          field_simp [hp0.ne', hb0.ne']
          ring
        rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hcont.intervalIntegrable)
              (Eventually.of_forall fun _ => by positivity),
            ← intervalIntegral.integral_of_le hab, hval]
        exact ENNReal.ofReal_le_ofReal (by have : 0 < 1 / b := div_pos one_pos hb0; linarith)
      calc ENNReal.ofReal (p.1 * |w_xx p|) * ∫⁻ h in Ici (p.1 / 2), ENNReal.ofReal (1 / h ^ 2)
          ≤ ENNReal.ofReal (p.1 * |w_xx p|) * ENNReal.ofReal (2 / p.1) := mul_le_mul' le_rfl hint_inv
        _ = ENNReal.ofReal (p.1 * |w_xx p| * (2 / p.1)) := (ENNReal.ofReal_mul (mul_nonneg hp0.le (abs_nonneg _))).symm
        _ = 2 * ‖w_xx p‖ₑ := by
              have : p.1 * |w_xx p| * (2 / p.1) = 2 * |w_xx p| := by field_simp [hp0.ne']
              rw [this, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat,
                  ← ofReal_norm, Real.norm_eq_abs]
    calc ∫⁻ p in halfPlane, (∫⁻ h in Ioi (0 : ℝ),
            if p.1 ≤ 2 * h then ENNReal.ofReal (p.1 * |w_xx p|) / ENNReal.ofReal (h ^ 2) else 0)
        ≤ ∫⁻ p in halfPlane, 2 * ‖w_xx p‖ₑ := setLIntegral_mono' (measurableSet_Ioi.prod MeasurableSet.univ) hinner
      _ = 2 * ∫⁻ p in halfPlane, ‖w_xx p‖ₑ := lintegral_const_mul' 2 _ (by simp)
  -- Second and third terms: ∫⁻ h > 0, ∫⁻ y, ‖w_yy (h, y)‖ₑ = ∫⁻_Ω ‖w_yy‖ₑ, and with 2h gives (1/2) ∫⁻_Ω ‖w_yy‖ₑ
  have hI2 : ∫⁻ h in Ioi (0 : ℝ), ∫⁻ y : ℝ, ‖w_yy (h, y)‖ₑ = ∫⁻ p in halfPlane, ‖w_yy p‖ₑ := by
    rw [halfPlane, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    exact (lintegral_prod _ hcy2.measurable.enorm.aemeasurable).symm
  have hI3 : ∫⁻ h in Ioi (0 : ℝ), ∫⁻ y : ℝ, ‖w_yy (2 * h, y)‖ₑ = (2 : ENNReal)⁻¹ * ∫⁻ p in halfPlane, ‖w_yy p‖ₑ := by
    rw [← hI2]
    have hcov : ∫⁻ h in Ioi (0 : ℝ), ∫⁻ y : ℝ, ‖w_yy (2 * h, y)‖ₑ =
        ∫⁻ h : ℝ, (Ioi (0 : ℝ)).indicator (fun t => ∫⁻ y : ℝ, ‖w_yy (t, y)‖ₑ) (2 * h) := by
      rw [← lintegral_indicator measurableSet_Ioi]
      congr 1; ext h
      by_cases hh : 0 < h
      · have h2h : 0 < 2 * h := by linarith
        simp [Set.indicator, hh, h2h]
      · have h2h : ¬ (0 < 2 * h) := fun h' => hh (by linarith)
        simp [Set.indicator, hh, h2h]
    have hm_ind : Measurable ((Ioi (0 : ℝ)).indicator (fun t => ∫⁻ y : ℝ, ‖w_yy (t, y)‖ₑ)) :=
      (hcy2.measurable.enorm.lintegral_prod_right').indicator measurableSet_Ioi
    rw [hcov, ← lintegral_map hm_ind (measurable_const_mul (2 : ℝ)),
        Real.map_volume_mul_left (by norm_num : (2 : ℝ) ≠ 0), lintegral_smul_measure]
    simp [ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_ofNat, lintegral_indicator measurableSet_Ioi]
  -- Combine all three terms

  calc ∫⁻ h in Ioi (0 : ℝ),
        (∫⁻ y : ℝ, ‖w (0, y + h) - 2 * w (0, y) + w (0, y - h)‖ₑ) / ENNReal.ofReal (h ^ 2)
      ≤ ∫⁻ h in Ioi (0 : ℝ),
          (4 * ((∫⁻ y : ℝ, ∫⁻ s in Ioc (0 : ℝ) (2 * h), ENNReal.ofReal (s * |w_xx (s, y)|)) / ENNReal.ofReal (h ^ 2)) +
          4 * (∫⁻ y : ℝ, ‖w_yy (h, y)‖ₑ) +
          2 * (∫⁻ y : ℝ, ‖w_yy (2 * h, y)‖ₑ)) := setLIntegral_mono' measurableSet_Ioi hstep
    _ = 4 * (∫⁻ h in Ioi (0 : ℝ),
            (∫⁻ y : ℝ, ∫⁻ s in Ioc (0 : ℝ) (2 * h), ENNReal.ofReal (s * |w_xx (s, y)|)) / ENNReal.ofReal (h ^ 2)) +
        4 * (∫⁻ h in Ioi (0 : ℝ), ∫⁻ y : ℝ, ‖w_yy (h, y)‖ₑ) +
        2 * (∫⁻ h in Ioi (0 : ℝ), ∫⁻ y : ℝ, ‖w_yy (2 * h, y)‖ₑ) := by
          have hm_yy : Measurable (fun h : ℝ => ∫⁻ y : ℝ, ‖w_yy (h, y)‖ₑ) :=
            hcy2.measurable.enorm.lintegral_prod_right'
          have hm_yy2 : Measurable (fun h : ℝ => 2 * ∫⁻ y : ℝ, ‖w_yy (2 * h, y)‖ₑ) :=
            (hm_yy.comp (measurable_const.mul measurable_id)).const_mul 2
          have hm_yy4 : Measurable (fun h : ℝ => 4 * ∫⁻ y : ℝ, ‖w_yy (h, y)‖ₑ) :=
            hm_yy.const_mul 4
          rw [lintegral_add_right _ hm_yy2,
              lintegral_add_right _ hm_yy4,
              lintegral_const_mul' 4 _ (by simp),
              lintegral_const_mul' 4 _ (by simp),
              lintegral_const_mul' 2 _ (by simp)]
    _ ≤ 4 * (2 * ∫⁻ p in halfPlane, ‖w_xx p‖ₑ) +
        4 * (∫⁻ p in halfPlane, ‖w_yy p‖ₑ) +
        2 * ((2 : ENNReal)⁻¹ * ∫⁻ p in halfPlane, ‖w_yy p‖ₑ) := by
          rw [hI2, hI3]
          exact add_le_add (add_le_add (mul_le_mul' le_rfl hI1) le_rfl) le_rfl
    _ = 8 * (∫⁻ p in halfPlane, ‖w_xx p‖ₑ) + 5 * (∫⁻ p in halfPlane, ‖w_yy p‖ₑ) := by
          have h2inv : (2 : ENNReal) * ((2 : ENNReal)⁻¹ * ∫⁻ p in halfPlane, ‖w_yy p‖ₑ) =
              ∫⁻ p in halfPlane, ‖w_yy p‖ₑ := by
            rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]
          rw [h2inv, ← mul_assoc]
          have h42 : (4 : ENNReal) * 2 = 8 := by norm_num
          rw [h42, add_assoc]
          congr 1
          have h41 : (4 : ENNReal) * (∫⁻ p in halfPlane, ‖w_yy p‖ₑ) + ∫⁻ p in halfPlane, ‖w_yy p‖ₑ =
              (4 + 1) * ∫⁻ p in halfPlane, ‖w_yy p‖ₑ := by rw [add_mul, one_mul]
          rw [h41]; norm_num



/-! ### Section 2b: Shifted 2D Mollification and `InW21WithTrace u g → InB111 g` -/

lemma ρs_le {ε : ℝ} (hε : 0 < ε) (z : ℝ) : ρs ε z ≤ ε⁻¹ / rawBumpMass := by
  unfold ρs ρ
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (inv_nonneg.mpr hε.le) (rawBumpFn_le_one _))
    rawBumpMass_pos.le

lemma ρs_contDiff {ε : ℝ} (_hε : 0 < ε) : ContDiff ℝ ∞ (ρs ε) :=
  contDiff_const.mul (ρ_contDiff.comp (contDiff_id.div_const ε))

lemma ρs_hasCompactSupport {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (ρs ε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -ε / 2) (b := ε / 2)) ?_
  intro z hz
  by_contra hnot
  have hge : ε / 2 ≤ |z| := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact hz (ρs_eq_zero_of_abs_ge hε hge)

lemma exists_bound_deriv_ρs {ε : ℝ} (hε : 0 < ε) : ∃ D : ℝ, 0 ≤ D ∧ ∀ z : ℝ, |deriv (ρs ε) z| ≤ D := by
  have hcd : Continuous (deriv (ρs ε)) := (ρs_contDiff hε).continuous_deriv (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := -ε) (b := ε)).exists_bound_of_continuousOn hcd.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : z ∈ Icc (-ε) ε
  · exact (show |deriv (ρs ε) z| ≤ C by simpa [Real.norm_eq_abs] using hC z hz).trans (le_max_left _ _)
  · have hzero : deriv (ρs ε) z = 0 := by
      have hev : ρs ε =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        simp only [Set.mem_Icc, not_and_or, not_le] at hz
        rcases hz with h | h
        · filter_upwards [isOpen_Iio.mem_nhds (show z < -ε / 2 by linarith)] with t ht
          exact ρs_eq_zero_of_abs_ge hε (by rw [abs_of_neg (by linarith [ht.out])]; linarith [ht.out])
        · filter_upwards [isOpen_Ioi.mem_nhds (show ε / 2 < z by linarith)] with t ht
          exact ρs_eq_zero_of_abs_ge hε (by rw [abs_of_pos (by linarith [ht.out])]; linarith [ht.out])
      rw [hev.deriv_eq, deriv_const]
    rw [hzero, abs_zero]
    exact le_max_right _ _

/-- Shifted 2D mollification of `f` on `Ω = (0, ∞) × ℝ`, evaluated on `[0, ∞) × ℝ`. -/
noncomputable def moll2D (f : ℝ × ℝ → ℝ) (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ q in halfPlane, ρs ε (p.1 + 2 * ε - q.1) * ρs ε (p.2 - q.2) * f q

lemma moll2D_continuous {f : ℝ × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : IntegrableOn f halfPlane volume) : Continuous (moll2D f ε) := by
  set M := ε⁻¹ / rawBumpMass
  have hM : 0 ≤ M := div_nonneg (inv_nonneg.mpr hε.le) rawBumpMass_pos.le
  refine continuous_of_dominated (bound := fun q => M * M * ‖f q‖) ?_ ?_ ?_ ?_
  · intro p
    have hc : Continuous (fun q : ℝ × ℝ => ρs ε (p.1 + 2 * ε - q.1) * ρs ε (p.2 - q.2)) :=
      ((ρs_contDiff hε).continuous.comp (continuous_const.sub continuous_fst)).mul
        ((ρs_contDiff hε).continuous.comp (continuous_const.sub continuous_snd))
    exact (hc.aestronglyMeasurable).mul hf.aestronglyMeasurable
  · intro p
    refine Eventually.of_forall fun q => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
        abs_of_nonneg (ρs_nonneg hε _), abs_of_nonneg (ρs_nonneg hε _), ← Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (ρs_le hε _) (ρs_le hε _) (ρs_nonneg hε _) hM) (norm_nonneg _)
  · exact hf.norm.const_mul (M * M)
  · refine Eventually.of_forall fun q => ?_
    exact (((ρs_contDiff hε).continuous.comp ((continuous_fst.add continuous_const).sub continuous_const)).mul
      ((ρs_contDiff hε).continuous.comp (continuous_snd.sub continuous_const))).mul continuous_const

lemma moll2D_hasDerivAt_x_raw {f : ℝ × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : IntegrableOn f halfPlane volume) (x y : ℝ) :
    HasDerivAt (fun t => moll2D f ε (t, y))
      (∫ q in halfPlane, deriv (ρs ε) (x + 2 * ε - q.1) * ρs ε (y - q.2) * f q) x := by
  set M := ε⁻¹ / rawBumpMass
  have hM : 0 ≤ M := div_nonneg (inv_nonneg.mpr hε.le) rawBumpMass_pos.le
  obtain ⟨D, hD, hDbound⟩ := exists_bound_deriv_ρs hε
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict halfPlane)
    (F := fun t (q : ℝ × ℝ) => ρs ε (t + 2 * ε - q.1) * ρs ε (y - q.2) * f q)
    (F' := fun t (q : ℝ × ℝ) => deriv (ρs ε) (t + 2 * ε - q.1) * ρs ε (y - q.2) * f q)
    (x₀ := x) (s := Metric.ball x 1) (Metric.ball_mem_nhds x one_pos)
    (bound := fun q => D * M * ‖f q‖)
    (by
      refine Eventually.of_forall fun t => ?_
      have hc : Continuous (fun q : ℝ × ℝ => ρs ε (t + 2 * ε - q.1) * ρs ε (y - q.2)) :=
        ((ρs_contDiff hε).continuous.comp (continuous_const.sub continuous_fst)).mul
          ((ρs_contDiff hε).continuous.comp (continuous_const.sub continuous_snd))
      exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (by
      have hc : Continuous (fun q : ℝ × ℝ => ρs ε (x + 2 * ε - q.1) * ρs ε (y - q.2)) :=
        ((ρs_contDiff hε).continuous.comp (continuous_const.sub continuous_fst)).mul
          ((ρs_contDiff hε).continuous.comp (continuous_const.sub continuous_snd))
      refine (hf.norm.const_mul (M * M)).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
        (Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (ρs_nonneg hε _), abs_of_nonneg (ρs_nonneg hε _), ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (ρs_le hε _) (ρs_le hε _) (ρs_nonneg hε _) hM) (norm_nonneg _))
    (by
      have hcd : Continuous (deriv (ρs ε)) := (ρs_contDiff hε).continuous_deriv (WithTop.coe_le_coe.mpr le_top)
      have hc : Continuous (fun q : ℝ × ℝ => deriv (ρs ε) (x + 2 * ε - q.1) * ρs ε (y - q.2)) :=
        (hcd.comp (continuous_const.sub continuous_fst)).mul
          ((ρs_contDiff hε).continuous.comp (continuous_const.sub continuous_snd))
      exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (by
      refine Eventually.of_forall fun q t _ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ρs_nonneg hε _), ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hDbound _) (ρs_le hε _) (ρs_nonneg hε _) hD) (abs_nonneg _))
    (hf.norm.const_mul (D * M))
    (by
      refine Eventually.of_forall fun q t _ => ?_
      have hd1 : HasDerivAt (fun s => s + 2 * ε - q.1) 1 t := by
        simpa using ((hasDerivAt_id t).add_const (2 * ε)).sub_const q.1
      have hd2 : HasDerivAt (fun s => ρs ε (s + 2 * ε - q.1)) (deriv (ρs ε) (t + 2 * ε - q.1)) t := by
        have hdiff : DifferentiableAt ℝ (ρs ε) (t + 2 * ε - q.1) :=
          ((ρs_contDiff hε).differentiable (by simp)).differentiableAt
        simpa [Function.comp_def] using hdiff.hasDerivAt.comp t hd1
      exact (hd2.mul_const _).mul_const _)
  exact h.2

lemma moll2D_hasDerivAt_y_raw {f : ℝ × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : IntegrableOn f halfPlane volume) (x y : ℝ) :
    HasDerivAt (fun t => moll2D f ε (x, t))
      (∫ q in halfPlane, ρs ε (x + 2 * ε - q.1) * deriv (ρs ε) (y - q.2) * f q) y := by
  set M := ε⁻¹ / rawBumpMass
  have hM : 0 ≤ M := div_nonneg (inv_nonneg.mpr hε.le) rawBumpMass_pos.le
  obtain ⟨D, hD, hDbound⟩ := exists_bound_deriv_ρs hε
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict halfPlane)
    (F := fun t (q : ℝ × ℝ) => ρs ε (x + 2 * ε - q.1) * ρs ε (t - q.2) * f q)
    (F' := fun t (q : ℝ × ℝ) => ρs ε (x + 2 * ε - q.1) * deriv (ρs ε) (t - q.2) * f q)
    (x₀ := y) (s := Metric.ball y 1) (Metric.ball_mem_nhds y one_pos)
    (bound := fun q => M * D * ‖f q‖)
    (by
      refine Eventually.of_forall fun t => ?_
      have hc : Continuous (fun q : ℝ × ℝ => ρs ε (x + 2 * ε - q.1) * ρs ε (t - q.2)) :=
        ((ρs_contDiff hε).continuous.comp (continuous_const.sub continuous_fst)).mul
          ((ρs_contDiff hε).continuous.comp (continuous_const.sub continuous_snd))
      exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (by
      have hc : Continuous (fun q : ℝ × ℝ => ρs ε (x + 2 * ε - q.1) * ρs ε (y - q.2)) :=
        ((ρs_contDiff hε).continuous.comp (continuous_const.sub continuous_fst)).mul
          ((ρs_contDiff hε).continuous.comp (continuous_const.sub continuous_snd))
      refine (hf.norm.const_mul (M * M)).mono' (hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
        (Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg (ρs_nonneg hε _), abs_of_nonneg (ρs_nonneg hε _), ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (ρs_le hε _) (ρs_le hε _) (ρs_nonneg hε _) hM) (norm_nonneg _))
    (by
      have hcd : Continuous (deriv (ρs ε)) := (ρs_contDiff hε).continuous_deriv (WithTop.coe_le_coe.mpr le_top)
      have hc : Continuous (fun q : ℝ × ℝ => ρs ε (x + 2 * ε - q.1) * deriv (ρs ε) (y - q.2)) :=
        ((ρs_contDiff hε).continuous.comp (continuous_const.sub continuous_fst)).mul
          (hcd.comp (continuous_const.sub continuous_snd))
      exact hc.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (by
      refine Eventually.of_forall fun q t _ => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (ρs_nonneg hε _), ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (ρs_le hε _) (hDbound _) (abs_nonneg _) hM) (abs_nonneg _))
    (hf.norm.const_mul (M * D))
    (by
      refine Eventually.of_forall fun q t _ => ?_
      have hd1 : HasDerivAt (fun s => s - q.2) 1 t := by
        simpa using (hasDerivAt_id t).sub_const q.2
      have hd2 : HasDerivAt (fun s => ρs ε (s - q.2)) (deriv (ρs ε) (t - q.2)) t := by
        have hdiff : DifferentiableAt ℝ (ρs ε) (t - q.2) :=
          ((ρs_contDiff hε).differentiable (by simp)).differentiableAt
        simpa [Function.comp_def] using hdiff.hasDerivAt.comp t hd1
      exact (hd2.const_mul _).mul_const _)
  exact h.2

/-- Smooth compactly supported test function `Φ(a, b) = ρ_ε(x + 2ε - a) * ρ_ε(y - b)` supported in `Ω`. -/
noncomputable def mollKernel (ε x y : ℝ) (q : ℝ × ℝ) : ℝ :=
  ρs ε (x + 2 * ε - q.1) * ρs ε (y - q.2)

lemma mollKernel_contDiff {ε : ℝ} (hε : 0 < ε) (x y : ℝ) : ContDiff ℝ ∞ (mollKernel ε x y) :=
  ((ρs_contDiff hε).comp (contDiff_const.sub contDiff_fst)).mul
    ((ρs_contDiff hε).comp (contDiff_const.sub contDiff_snd))

lemma mollKernel_tsupport_subset {ε x y : ℝ} (hε : 0 < ε) :
    tsupport (mollKernel ε x y) ⊆ Icc (x + 3 * ε / 2) (x + 5 * ε / 2) ×ˢ Icc (y - ε / 2) (y + ε / 2) := by
  refine closure_minimal ?_ (isClosed_Icc.prod isClosed_Icc)
  intro q hq
  by_contra hnot
  apply hq
  unfold mollKernel
  simp only [Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hnot
  rcases hnot with (h | h) | (h | h)
  · have hge : ε / 2 ≤ |x + 2 * ε - q.1| := by rw [abs_of_pos (by linarith)]; linarith
    rw [ρs_eq_zero_of_abs_ge hε hge, zero_mul]
  · have hge : ε / 2 ≤ |x + 2 * ε - q.1| := by rw [abs_of_neg (by linarith)]; linarith
    rw [ρs_eq_zero_of_abs_ge hε hge, zero_mul]
  · have hge : ε / 2 ≤ |y - q.2| := by rw [abs_of_pos (by linarith)]; linarith
    rw [ρs_eq_zero_of_abs_ge hε hge, mul_zero]
  · have hge : ε / 2 ≤ |y - q.2| := by rw [abs_of_neg (by linarith)]; linarith
    rw [ρs_eq_zero_of_abs_ge hε hge, mul_zero]

lemma mollKernel_hasCompactSupport {ε : ℝ} (hε : 0 < ε) (x y : ℝ) :
    HasCompactSupport (mollKernel ε x y) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod isCompact_Icc)
    (subset_tsupport _ |>.trans (mollKernel_tsupport_subset hε))

lemma mollKernel_tsupport_subset_halfPlane {ε x y : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    tsupport (mollKernel ε x y) ⊆ halfPlane := by
  intro q hq
  have hmem := mollKernel_tsupport_subset hε hq
  exact ⟨by show 0 < q.1; linarith [hmem.1.1], trivial⟩

lemma mollKernel_partialX {ε : ℝ} (hε : 0 < ε) (x y : ℝ) (q : ℝ × ℝ) :
    partialX (mollKernel ε x y) q = -(deriv (ρs ε) (x + 2 * ε - q.1) * ρs ε (y - q.2)) := by
  unfold partialX mollKernel
  have hd1 : HasDerivAt (fun a => x + 2 * ε - a) (-1) q.1 :=
    (hasDerivAt_id q.1).const_sub (x + 2 * ε)
  have hd2 : HasDerivAt (fun a => ρs ε (x + 2 * ε - a)) (deriv (ρs ε) (x + 2 * ε - q.1) * (-1)) q.1 := by
    have hdiff : DifferentiableAt ℝ (ρs ε) (x + 2 * ε - q.1) :=
      ((ρs_contDiff hε).differentiable (by simp)).differentiableAt
    simpa [Function.comp_def] using hdiff.hasDerivAt.comp q.1 hd1
  rw [(hd2.mul_const (ρs ε (y - q.2))).deriv]
  ring

lemma mollKernel_partialY {ε : ℝ} (hε : 0 < ε) (x y : ℝ) (q : ℝ × ℝ) :
    partialY (mollKernel ε x y) q = -(ρs ε (x + 2 * ε - q.1) * deriv (ρs ε) (y - q.2)) := by
  unfold partialY mollKernel
  have hd1 : HasDerivAt (fun b => y - b) (-1) q.2 :=
    (hasDerivAt_id q.2).const_sub y
  have hd2 : HasDerivAt (fun b => ρs ε (y - b)) (deriv (ρs ε) (y - q.2) * (-1)) q.2 := by
    have hdiff : DifferentiableAt ℝ (ρs ε) (y - q.2) :=
      ((ρs_contDiff hε).differentiable (by simp)).differentiableAt
    simpa [Function.comp_def] using hdiff.hasDerivAt.comp q.2 hd1
  rw [(hd2.const_mul (ρs ε (x + 2 * ε - q.1))).deriv]
  ring

lemma moll2D_lintegral_le {f : ℝ × ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hf : IntegrableOn f halfPlane volume) :
    ∫⁻ p in halfPlane, ‖moll2D f ε p‖ₑ ≤ ∫⁻ q in halfPlane, ‖f q‖ₑ := by
  have hpoint : ∀ p : ℝ × ℝ, ‖moll2D f ε p‖ₑ ≤
      ∫⁻ q in halfPlane, ENNReal.ofReal (ρs ε (p.1 + 2 * ε - q.1) * ρs ε (p.2 - q.2)) * ‖f q‖ₑ := by
    intro p
    calc ‖moll2D f ε p‖ₑ
        ≤ ∫⁻ q in halfPlane, ‖ρs ε (p.1 + 2 * ε - q.1) * ρs ε (p.2 - q.2) * f q‖ₑ :=
          enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ q in halfPlane, ENNReal.ofReal (ρs ε (p.1 + 2 * ε - q.1) * ρs ε (p.2 - q.2)) * ‖f q‖ₑ := by
          refine lintegral_congr fun q => ?_
          rw [enorm_mul, ← ofReal_norm, Real.norm_eq_abs,
              abs_of_nonneg (mul_nonneg (ρs_nonneg hε _) (ρs_nonneg hε _))]
  calc ∫⁻ p in halfPlane, ‖moll2D f ε p‖ₑ
      ≤ ∫⁻ p in halfPlane, ∫⁻ q in halfPlane,
          ENNReal.ofReal (ρs ε (p.1 + 2 * ε - q.1) * ρs ε (p.2 - q.2)) * ‖f q‖ₑ :=
        lintegral_mono hpoint
    _ = ∫⁻ q in halfPlane, ∫⁻ p in halfPlane,
          ENNReal.ofReal (ρs ε (p.1 + 2 * ε - q.1) * ρs ε (p.2 - q.2)) * ‖f q‖ₑ := by
        have hm1 : Measurable (fun r : (ℝ × ℝ) × (ℝ × ℝ) =>
            ENNReal.ofReal (ρs ε (r.1.1 + 2 * ε - r.2.1) * ρs ε (r.1.2 - r.2.2))) :=
          ENNReal.measurable_ofReal.comp
            (((ρs_contDiff hε).continuous.comp
                (((continuous_fst.comp continuous_fst).add continuous_const).sub
                  (continuous_fst.comp continuous_snd))).mul
              ((ρs_contDiff hε).continuous.comp
                ((continuous_snd.comp continuous_fst).sub (continuous_snd.comp continuous_snd)))).measurable
        have hm2 : AEMeasurable (fun r : (ℝ × ℝ) × (ℝ × ℝ) => ‖f r.2‖ₑ)
            ((volume.restrict halfPlane).prod (volume.restrict halfPlane)) :=
          hf.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        exact lintegral_lintegral_swap (hm1.aemeasurable.mul hm2)
    _ ≤ ∫⁻ q in halfPlane, ‖f q‖ₑ := by
        refine lintegral_mono fun q => ?_
        rw [lintegral_mul_const'' _ (by
          exact (ENNReal.measurable_ofReal.comp
            (((ρs_contDiff hε).continuous.comp ((continuous_fst.add continuous_const).sub continuous_const)).mul
              ((ρs_contDiff hε).continuous.comp (continuous_snd.sub continuous_const))).measurable).aemeasurable)]
        have hker : ∫⁻ p in halfPlane, ENNReal.ofReal (ρs ε (p.1 + 2 * ε - q.1) * ρs ε (p.2 - q.2)) ≤ 1 := by
          calc ∫⁻ p in halfPlane, ENNReal.ofReal (ρs ε (p.1 + 2 * ε - q.1) * ρs ε (p.2 - q.2))
              ≤ ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (ρs ε (p.1 + 2 * ε - q.1) * ρs ε (p.2 - q.2)) :=
                setLIntegral_le_lintegral _ _
            _ = ∫⁻ x : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (ρs ε (x + 2 * ε - q.1)) * ENNReal.ofReal (ρs ε (y - q.2)) := by
                rw [Measure.volume_eq_prod, lintegral_prod _ (by
                  exact (ENNReal.measurable_ofReal.comp
                    (((ρs_contDiff hε).continuous.comp ((continuous_fst.add continuous_const).sub continuous_const)).mul
                      ((ρs_contDiff hε).continuous.comp (continuous_snd.sub continuous_const))).measurable).aemeasurable)]
                refine lintegral_congr fun x => lintegral_congr fun y => ?_
                exact ENNReal.ofReal_mul (ρs_nonneg hε _)
            _ = (∫⁻ x : ℝ, ENNReal.ofReal (ρs ε (x + 2 * ε - q.1))) *
                (∫⁻ y : ℝ, ENNReal.ofReal (ρs ε (y - q.2))) := by
                have hm_y : Measurable (fun y : ℝ => ENNReal.ofReal (ρs ε (y - q.2))) :=
                  ENNReal.measurable_ofReal.comp ((ρs_contDiff hε).continuous.comp (continuous_id.sub continuous_const)).measurable
                have hm_x : Measurable (fun x : ℝ => ENNReal.ofReal (ρs ε (x + 2 * ε - q.1))) :=
                  ENNReal.measurable_ofReal.comp ((ρs_contDiff hε).continuous.comp ((continuous_id.add continuous_const).sub continuous_const)).measurable
                simp_rw [lintegral_const_mul _ hm_y]
                rw [lintegral_mul_const _ hm_x]
            _ = 1 := by
                have h1 : ∫⁻ x : ℝ, ENNReal.ofReal (ρs ε (x + 2 * ε - q.1)) = 1 := by
                  have hrew : (fun x : ℝ => ENNReal.ofReal (ρs ε (x + 2 * ε - q.1))) =
                      fun x : ℝ => ENNReal.ofReal (ρs ε (x + (2 * ε - q.1))) := by
                    ext x; ring_nf
                  rw [hrew, lintegral_add_right_eq_self (fun x => ENNReal.ofReal (ρs ε x)),
                      ← ofReal_integral_eq_lintegral_ofReal (integrable_ρs hε) (Eventually.of_forall (ρs_nonneg hε)),
                      integral_ρs hε, ENNReal.ofReal_one]
                have h2 : ∫⁻ y : ℝ, ENNReal.ofReal (ρs ε (y - q.2)) = 1 := by
                  have hrew : (fun y : ℝ => ENNReal.ofReal (ρs ε (y - q.2))) =
                      fun y : ℝ => ENNReal.ofReal (ρs ε (y + (-q.2))) := by
                    ext y; ring_nf
                  rw [hrew, lintegral_add_right_eq_self (fun y => ENNReal.ofReal (ρs ε y)),
                      ← ofReal_integral_eq_lintegral_ofReal (integrable_ρs hε) (Eventually.of_forall (ρs_nonneg hε)),
                      integral_ρs hε, ENNReal.ofReal_one]
                rw [h1, h2, mul_one]
        calc (∫⁻ p in halfPlane, ENNReal.ofReal (ρs ε (p.1 + 2 * ε - q.1) * ρs ε (p.2 - q.2))) * ‖f q‖ₑ
            ≤ 1 * ‖f q‖ₑ := mul_le_mul' hker le_rfl
          _ = ‖f q‖ₑ := one_mul _

/-- Auxiliary antiderivative cutoff `χ_ε(a) = η(a / (4ε)) * ∫ s in a..(3ε), ρ_ε(2ε - s)` for the trace identity. -/
noncomputable def χCut (ε a : ℝ) : ℝ :=
  η (a / (4 * ε)) * ∫ s in a..(3 * ε), ρs ε (2 * ε - s)

lemma χCut_antideriv_hasDerivAt {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    HasDerivAt (fun t => ∫ s in t..(3 * ε), ρs ε (2 * ε - s)) (-ρs ε (2 * ε - a)) a := by
  have hc : Continuous (fun s => ρs ε (2 * ε - s)) :=
    (ρs_contDiff hε).continuous.comp (continuous_const.sub continuous_id)
  have h1 := intervalIntegral.integral_hasDerivAt_left (hc.intervalIntegrable a (3 * ε))
    (hc.stronglyMeasurableAtFilter volume (𝓝 a)) hc.continuousAt
  exact h1

lemma χCut_contDiff {ε : ℝ} (hε : 0 < ε) : ContDiff ℝ ∞ (χCut ε) := by
  have hanti : ContDiff ℝ ∞ (fun t => ∫ s in t..(3 * ε), ρs ε (2 * ε - s)) := by
    rw [contDiff_infty]
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero, contDiff_zero]
      exact continuous_iff_continuousAt.mpr fun t => (χCut_antideriv_hasDerivAt hε t).continuousAt
    | succ k _ =>
      rw [Nat.cast_succ, contDiff_succ_iff_deriv]
      refine ⟨fun t => (χCut_antideriv_hasDerivAt hε t).differentiableAt, ?_⟩
      have hdeq : deriv (fun t => ∫ s in t..(3 * ε), ρs ε (2 * ε - s)) = fun t => -ρs ε (2 * ε - t) := by
        ext t; exact (χCut_antideriv_hasDerivAt hε t).deriv
      rw [hdeq]
      exact ⟨fun h => by simp at h, ((ρs_contDiff hε).comp (contDiff_const.sub contDiff_id)).neg.of_le (WithTop.coe_le_coe.mpr le_top)⟩
  exact (η_contDiff.comp (contDiff_id.div_const (4 * ε))).mul hanti

lemma χCut_hasCompactSupport {ε : ℝ} (hε : 0 < ε) : HasCompactSupport (χCut ε) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(8 * ε)) (b := 8 * ε)) ?_
  intro a ha
  by_contra hnot
  apply ha
  unfold χCut
  have hge : 2 ≤ |a / (4 * ε)| := by
    rw [abs_div, abs_of_pos (by linarith : 0 < 4 * ε), le_div_iff₀ (by linarith)]
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  rw [η_eq_zero_of_abs_ge hge, zero_mul]

lemma χCut_zero {ε : ℝ} (hε : 0 < ε) : χCut ε 0 = 1 := by
  unfold χCut
  rw [zero_div, η_eq_one_of_abs_le (by norm_num), one_mul]
  have h1 : (∫ s in (0 : ℝ)..(3 * ε), ρs ε (2 * ε - s)) = ∫ t in (-ε)..(2 * ε), ρs ε t := by
    have := intervalIntegral.integral_comp_sub_left (fun t => ρs ε t) (2 * ε) (a := 0) (b := 3 * ε)
    simp only [show 2 * ε - 3 * ε = -ε by ring, show 2 * ε - 0 = 2 * ε by ring] at this
    exact this
  rw [h1, intervalIntegral.integral_of_le (by linarith : -ε ≤ 2 * ε)]
  rw [← integral_indicator measurableSet_Ioc]
  have heq : (Ioc (-ε) (2 * ε)).indicator (ρs ε) = ρs ε := by
    ext t
    by_cases ht : t ∈ Ioc (-ε) (2 * ε)
    · exact Set.indicator_of_mem ht _
    · rw [Set.indicator_of_notMem ht]
      symm
      have hge : ε / 2 ≤ |t| := by
        simp only [Set.mem_Ioc, not_and_or, not_lt, not_le] at ht
        rcases ht with h | h
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      exact ρs_eq_zero_of_abs_ge hε hge
  rw [heq, integral_ρs hε]

lemma χCut_eq_zero_of_ge {ε a : ℝ} (hε : 0 < ε) (ha : 3 * ε ≤ a) : χCut ε a = 0 := by
  unfold χCut
  have hint0 : ∫ s in a..(3 * ε), ρs ε (2 * ε - s) = 0 := by
    rw [intervalIntegral.integral_symm]
    have h0 : ∫ s in (3 * ε)..a, ρs ε (2 * ε - s) = ∫ _ in (3 * ε)..a, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [Set.uIcc_of_le ha] at hs
      have hge : ε / 2 ≤ |2 * ε - s| := by
        rw [abs_of_neg (by linarith [hs.1])]; linarith [hs.1]
      exact ρs_eq_zero_of_abs_ge hε hge
    rw [h0]; simp
  rw [hint0, mul_zero]

lemma χCut_abs_le_one {ε a : ℝ} (hε : 0 < ε) (_ha : 0 < a) : |χCut ε a| ≤ 1 := by
  by_cases ha3 : 3 * ε ≤ a
  · rw [χCut_eq_zero_of_ge hε ha3, abs_zero]; norm_num
  · push Not at ha3
    unfold χCut
    rw [abs_mul, abs_of_nonneg (η_nonneg _)]
    have hη1 : η (a / (4 * ε)) ≤ 1 := η_le_one _
    have hint_nn : 0 ≤ ∫ s in a..(3 * ε), ρs ε (2 * ε - s) :=
      intervalIntegral.integral_nonneg ha3.le fun s _ => ρs_nonneg hε _
    rw [abs_of_nonneg hint_nn]
    have hint_le : ∫ s in a..(3 * ε), ρs ε (2 * ε - s) ≤ 1 := by
      have h1 : (∫ s in a..(3 * ε), ρs ε (2 * ε - s)) = ∫ t in (2 * ε - 3 * ε)..(2 * ε - a), ρs ε t :=
        intervalIntegral.integral_comp_sub_left (fun t => ρs ε t) (2 * ε)
      rw [h1, intervalIntegral.integral_of_le (by linarith)]
      calc ∫ t in Ioc (2 * ε - 3 * ε) (2 * ε - a), ρs ε t
          ≤ ∫ t : ℝ, ρs ε t :=
            setIntegral_le_integral (integrable_ρs hε) (Eventually.of_forall (ρs_nonneg hε))
        _ = 1 := integral_ρs hε
    nlinarith [η_nonneg (a / (4 * ε))]

lemma χCut_deriv_pos {ε a : ℝ} (hε : 0 < ε) (ha : 0 < a) :
    deriv (χCut ε) a = -ρs ε (2 * ε - a) := by
  by_cases ha3 : a < 3.5 * ε
  · have hev : χCut ε =ᶠ[𝓝 a] fun t => ∫ s in t..(3 * ε), ρs ε (2 * ε - s) := by
      have hopen : IsOpen (Ioo (0 : ℝ) (3.5 * ε)) := isOpen_Ioo
      filter_upwards [hopen.mem_nhds ⟨ha, ha3⟩] with t ht
      unfold χCut
      have hle : |t / (4 * ε)| ≤ 1 := by
        rw [abs_of_pos (div_pos ht.1 (by linarith)), div_le_one (by linarith)]
        linarith [ht.2]
      rw [η_eq_one_of_abs_le hle, one_mul]
    rw [hev.deriv_eq, (χCut_antideriv_hasDerivAt hε a).deriv]
  · push Not at ha3
    have hev : χCut ε =ᶠ[𝓝 a] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioi.mem_nhds (show (3 * ε : ℝ) < a by linarith)] with t ht
      exact χCut_eq_zero_of_ge hε ht.le
    rw [hev.deriv_eq, deriv_const]
    have hge : ε / 2 ≤ |2 * ε - a| := by rw [abs_of_neg (by linarith)]; linarith
    rw [ρs_eq_zero_of_abs_ge hε hge, neg_zero]

/-- Trace convergence: `∫⁻ y, ‖moll2D u ε (0, y) - g y‖ₑ → 0` as `ε = 1/(n+1) → 0`. -/
lemma moll2D_trace_tendsto {u u_x : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (hu : IntegrableOn u halfPlane volume) (hg : Integrable g volume)
    (hux : IntegrableOn u_x halfPlane volume)
    (htrace : ∀ Φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      ∫ p in halfPlane, u p * partialX Φ p =
        -(∫ p in halfPlane, u_x p * Φ p) - ∫ y, g y * Φ (0, y)) :
    Tendsto (fun n : ℕ => ∫⁻ y : ℝ, ‖moll2D u (1 / ((n : ℝ) + 1)) (0, y) - g y‖ₑ) atTop (𝓝 0) := by
  have hdiff : ∀ {ε : ℝ} (hε : 0 < ε) (y : ℝ),
      moll2D u ε (0, y) - ∫ b : ℝ, ρs ε (y - b) * g b =
        ∫ p in halfPlane, χCut ε p.1 * ρs ε (y - p.2) * u_x p := by
    intro ε hε y
    let Φ : ℝ × ℝ → ℝ := fun q => χCut ε q.1 * ρs ε (y - q.2)
    have hΦcd : ContDiff ℝ ∞ Φ :=
      ((χCut_contDiff hε).comp contDiff_fst).mul
        ((ρs_contDiff hε).comp (contDiff_const.sub contDiff_snd))
    have hΦsupp : HasCompactSupport Φ := by
      refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_Icc (a := -(8 * ε)) (b := 8 * ε)).prod (isCompact_Icc (a := y - ε / 2) (b := y + ε / 2))) ?_
      intro q hq
      by_contra hnot
      apply hq
      simp only [Φ, Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hnot ⊢
      rcases hnot with (h | h) | (h | h)
      · have hge : 2 ≤ |q.1 / (4 * ε)| := by
          rw [abs_div, abs_of_pos (by linarith : 0 < 4 * ε), le_div_iff₀ (by linarith), abs_of_neg (by linarith)]
          linarith
        simp [χCut, η_eq_zero_of_abs_ge hge]
      · have hge : 2 ≤ |q.1 / (4 * ε)| := by
          rw [abs_div, abs_of_pos (by linarith : 0 < 4 * ε), le_div_iff₀ (by linarith), abs_of_pos (by linarith)]
          linarith
        simp [χCut, η_eq_zero_of_abs_ge hge]
      · have hge : ε / 2 ≤ |y - q.2| := by rw [abs_of_pos (by linarith)]; linarith
        rw [ρs_eq_zero_of_abs_ge hε hge, mul_zero]
      · have hge : ε / 2 ≤ |y - q.2| := by rw [abs_of_neg (by linarith)]; linarith
        rw [ρs_eq_zero_of_abs_ge hε hge, mul_zero]
    have hid := htrace Φ hΦcd hΦsupp
    have hpx : ∀ p ∈ halfPlane, u p * partialX Φ p =
        -(ρs ε (0 + 2 * ε - p.1) * ρs ε (y - p.2) * u p) := by
      intro p hp
      have hp0 : 0 < p.1 := hp.1
      have hderiv : partialX Φ p = deriv (χCut ε) p.1 * ρs ε (y - p.2) := by
        unfold partialX
        have hd : HasDerivAt (fun a => χCut ε a * ρs ε (y - p.2)) (deriv (χCut ε) p.1 * ρs ε (y - p.2)) p.1 :=
          (((χCut_contDiff hε).differentiable (by simp)).differentiableAt.hasDerivAt).mul_const _
        exact hd.deriv
      rw [hderiv, χCut_deriv_pos hε hp0, zero_add]
      ring
    have hlhs : ∫ p in halfPlane, u p * partialX Φ p = -moll2D u ε (0, y) := by
      rw [halfPlane, setIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) hpx, integral_neg]
      rfl
    have hux_eq : ∫ p in halfPlane, u_x p * Φ p = ∫ p in halfPlane, χCut ε p.1 * ρs ε (y - p.2) * u_x p := by
      refine integral_congr_ae (Eventually.of_forall fun p => ?_)
      simp only [Φ]; ring
    have hg_eq : ∫ b : ℝ, g b * Φ (0, b) = ∫ b : ℝ, ρs ε (y - b) * g b := by
      refine integral_congr_ae (Eventually.of_forall fun b => ?_)
      simp only [Φ, χCut_zero hε, one_mul]; ring
    rw [hlhs, hux_eq, hg_eq] at hid
    linarith
  have hbound : ∀ {ε : ℝ} (hε : 0 < ε),
      ∫⁻ y : ℝ, ‖moll2D u ε (0, y) - ∫ b : ℝ, ρs ε (y - b) * g b‖ₑ ≤
        ∫⁻ p in Ioc (0 : ℝ) (3 * ε) ×ˢ Set.univ, ‖u_x p‖ₑ := by
    intro ε hε
    calc ∫⁻ y : ℝ, ‖moll2D u ε (0, y) - ∫ b : ℝ, ρs ε (y - b) * g b‖ₑ
        = ∫⁻ y : ℝ, ‖∫ p in halfPlane, χCut ε p.1 * ρs ε (y - p.2) * u_x p‖ₑ := by
            refine lintegral_congr fun y => by rw [hdiff hε y]
      _ ≤ ∫⁻ y : ℝ, ∫⁻ p in halfPlane, ‖χCut ε p.1 * ρs ε (y - p.2) * u_x p‖ₑ :=
            lintegral_mono fun y => enorm_integral_le_lintegral_enorm _
      _ = ∫⁻ p in halfPlane, ∫⁻ y : ℝ, ‖χCut ε p.1 * ρs ε (y - p.2) * u_x p‖ₑ := by
            have hm1 : Measurable (fun r : ℝ × (ℝ × ℝ) => ‖χCut ε r.2.1 * ρs ε (r.1 - r.2.2)‖ₑ) :=
              (((χCut_contDiff hε).continuous.comp (continuous_fst.comp continuous_snd)).mul
                ((ρs_contDiff hε).continuous.comp (continuous_fst.sub (continuous_snd.comp continuous_snd)))).measurable.enorm
            have hm2 : AEMeasurable (fun r : ℝ × (ℝ × ℝ) => ‖u_x r.2‖ₑ)
                (volume.prod (volume.restrict halfPlane)) :=
              hux.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
            have hm_all : AEMeasurable (Function.uncurry fun (y : ℝ) (p : ℝ × ℝ) =>
                ‖χCut ε p.1 * ρs ε (y - p.2) * u_x p‖ₑ) (volume.prod (volume.restrict halfPlane)) := by
              have heq : (Function.uncurry fun (y : ℝ) (p : ℝ × ℝ) => ‖χCut ε p.1 * ρs ε (y - p.2) * u_x p‖ₑ) =
                  fun r => ‖χCut ε r.2.1 * ρs ε (r.1 - r.2.2)‖ₑ * ‖u_x r.2‖ₑ := by
                ext ⟨y, p⟩; exact enorm_mul _ _
              rw [heq]; exact hm1.aemeasurable.mul hm2
            rw [lintegral_lintegral_swap hm_all]
      _ ≤ ∫⁻ p in halfPlane, (Ioc (0 : ℝ) (3 * ε) ×ˢ Set.univ).indicator (fun p => ‖u_x p‖ₑ) p := by
            refine setLIntegral_mono' (measurableSet_Ioi.prod MeasurableSet.univ) fun p hp => ?_
            have hp0 : 0 < p.1 := hp.1
            by_cases hp3 : p.1 ≤ 3 * ε
            · rw [Set.indicator_of_mem (show p ∈ Ioc (0 : ℝ) (3 * ε) ×ˢ Set.univ from ⟨⟨hp0, hp3⟩, trivial⟩)]
              calc ∫⁻ y : ℝ, ‖χCut ε p.1 * ρs ε (y - p.2) * u_x p‖ₑ
                  ≤ ∫⁻ y : ℝ, ENNReal.ofReal (ρs ε (y - p.2)) * ‖u_x p‖ₑ := by
                      refine lintegral_mono fun y => ?_
                      rw [enorm_mul, enorm_mul]
                      have hχ1 : ‖χCut ε p.1‖ₑ ≤ 1 := by
                        rw [← ofReal_norm, Real.norm_eq_abs, ← ENNReal.ofReal_one]
                        exact ENNReal.ofReal_le_ofReal (χCut_abs_le_one hε hp0)
                      have hρ : ‖ρs ε (y - p.2)‖ₑ = ENNReal.ofReal (ρs ε (y - p.2)) := by
                        rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (ρs_nonneg hε _)]
                      rw [hρ]
                      calc ‖χCut ε p.1‖ₑ * ENNReal.ofReal (ρs ε (y - p.2)) * ‖u_x p‖ₑ
                          ≤ 1 * ENNReal.ofReal (ρs ε (y - p.2)) * ‖u_x p‖ₑ :=
                            mul_le_mul' (mul_le_mul' hχ1 le_rfl) le_rfl
                        _ = ENNReal.ofReal (ρs ε (y - p.2)) * ‖u_x p‖ₑ := by rw [one_mul]
                _ = (∫⁻ y : ℝ, ENNReal.ofReal (ρs ε (y - p.2))) * ‖u_x p‖ₑ :=
                      lintegral_mul_const _ (ENNReal.measurable_ofReal.comp
                        ((ρs_contDiff hε).continuous.comp (continuous_id.sub continuous_const)).measurable)
                _ = ‖u_x p‖ₑ := by
                      have h1 : ∫⁻ y : ℝ, ENNReal.ofReal (ρs ε (y - p.2)) = 1 := by
                        have hrew : (fun y : ℝ => ENNReal.ofReal (ρs ε (y - p.2))) =
                            fun y : ℝ => ENNReal.ofReal (ρs ε (y + (-p.2))) := by
                          ext y; ring_nf
                        rw [hrew, lintegral_add_right_eq_self (fun y => ENNReal.ofReal (ρs ε y)),
                            ← ofReal_integral_eq_lintegral_ofReal (integrable_ρs hε) (Eventually.of_forall (ρs_nonneg hε)),
                            integral_ρs hε, ENNReal.ofReal_one]
                      rw [h1, one_mul]
            · push Not at hp3
              rw [Set.indicator_of_notMem (fun h => not_le.mpr hp3 h.1.2)]
              simp [χCut_eq_zero_of_ge hε hp3.le]
      _ = ∫⁻ p in Ioc (0 : ℝ) (3 * ε) ×ˢ Set.univ, ‖u_x p‖ₑ := by
            rw [lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
                Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
                halfPlane, Set.inter_eq_left.mpr (Set.prod_mono Set.Ioc_subset_Ioi_self Set.Subset.rfl)]
  -- Both parts tend to 0 along ε_n = 1 / (n + 1)
  have hpart1 : Tendsto (fun n : ℕ => ∫⁻ p in Ioc (0 : ℝ) (3 * (1 / ((n : ℝ) + 1))) ×ˢ Set.univ, ‖u_x p‖ₑ)
      atTop (𝓝 0) := by
    let ux' := hux.aestronglyMeasurable.mk u_x
    have hux'_m : Measurable ux' := (hux.aestronglyMeasurable.stronglyMeasurable_mk).measurable
    have hux'_ae : u_x =ᵐ[volume.restrict halfPlane] ux' := hux.aestronglyMeasurable.ae_eq_mk
    have hrew : ∀ n : ℕ,
        (∫⁻ p in Ioc (0 : ℝ) (3 * (1 / ((n : ℝ) + 1))) ×ˢ Set.univ, ‖u_x p‖ₑ) =
          ∫⁻ p in halfPlane, (Ioc (0 : ℝ) (3 * (1 / ((n : ℝ) + 1))) ×ˢ Set.univ).indicator (fun p => ‖ux' p‖ₑ) p := by
      intro n
      rw [lintegral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
          Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ),
          halfPlane, Set.inter_eq_left.mpr (Set.prod_mono Set.Ioc_subset_Ioi_self Set.Subset.rfl)]
      exact lintegral_congr_ae (ae_restrict_of_ae_restrict_of_subset
        (Set.prod_mono Set.Ioc_subset_Ioi_self Set.Subset.rfl) (hux'_ae.mono fun p hp => by dsimp only; rw [hp]))
    simp_rw [hrew]
    rw [← lintegral_zero (μ := volume.restrict halfPlane)]
    have hbound_fin : ∫⁻ p in halfPlane, ‖ux' p‖ₑ ≠ ⊤ := by
      have heq : ∫⁻ p in halfPlane, ‖u_x p‖ₑ = ∫⁻ p in halfPlane, ‖ux' p‖ₑ :=
        lintegral_congr_ae (hux'_ae.mono fun p hp => by dsimp only; rw [hp])
      rw [← heq]; exact hux.2.ne
    refine tendsto_lintegral_of_dominated_convergence (fun p => ‖ux' p‖ₑ)
      (fun n => (hux'_m.enorm.indicator (measurableSet_Ioc.prod MeasurableSet.univ)))
      (fun n => Eventually.of_forall fun p => Set.indicator_le_self _ _ p)
      hbound_fin ?_
    rw [halfPlane, ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)]
    refine Eventually.of_forall fun p hp => ?_
    have hp0 : 0 < p.1 := hp.1
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (3 / p.1)) fun n hn => ?_
    have hlt : 3 * (1 / ((n : ℝ) + 1)) < p.1 := by
      have hceil : 3 / p.1 ≤ (n : ℝ) := (Nat.le_ceil (3 / p.1)).trans (Nat.cast_le.mpr hn)
      have hn1 : 3 / p.1 < (n : ℝ) + 1 := by linarith
      rw [mul_one_div, div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
      exact (div_lt_iff₀ hp0).mp hn1 |>.trans_eq (mul_comm _ _)
    exact Set.indicator_of_notMem (fun h => not_le.mpr hlt h.1.2) _
  have hpart2 : Tendsto (fun n : ℕ => ∫⁻ y : ℝ, ‖(∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b) - g y‖ₑ)
      atTop (𝓝 0) := by
    have hseq : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
        Eventually.of_forall fun n => show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity⟩
    have hmoll := ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((tendsto_l1_mollify hg).comp hseq)
    simp only [ENNReal.ofReal_zero] at hmoll
    refine hmoll.congr fun n => ?_
    have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hconv_int : Integrable (fun y : ℝ => ∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b) volume := by
      have hrew : (fun y : ℝ => ∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b) =
          fun y => ∫ z : ℝ, ρs (1 / ((n : ℝ) + 1)) z * g (y + z) := by
        ext y
        have h1 : (fun b : ℝ => ρs (1 / ((n : ℝ) + 1)) (y - b) * g b) =
            fun b => ρs (1 / ((n : ℝ) + 1)) (b - y) * g b := by
          ext b; rw [← ρs_even, neg_sub]
        rw [h1]
        simpa [add_sub_cancel_left] using (integral_add_left_eq_self (fun b => ρs (1 / ((n : ℝ) + 1)) (b - y) * g b) y).symm
      have hm : AEStronglyMeasurable (fun y : ℝ => ∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b) volume := by
        rw [hrew]
        exact (((ρs_contDiff hε).continuous.comp continuous_snd).aestronglyMeasurable.mul
          (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
            (Measure.quasiMeasurePreserving_fst.comp (measurePreserving_add_prod volume volume).quasiMeasurePreserving))).integral_prod_right'
      refine ⟨hm, ?_⟩
      change ∫⁻ y : ℝ, ‖∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b‖ₑ < ⊤
      have hle : ∫⁻ y : ℝ, ‖∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b‖ₑ ≤ ∫⁻ b : ℝ, ‖g b‖ₑ := by
        calc ∫⁻ y : ℝ, ‖∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b‖ₑ
            ≤ ∫⁻ y : ℝ, ∫⁻ b : ℝ, ENNReal.ofReal (ρs (1 / ((n : ℝ) + 1)) (y - b)) * ‖g b‖ₑ := by
              refine lintegral_mono fun y => (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun b => ?_)
              rw [enorm_mul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (ρs_nonneg hε _)]
          _ = ∫⁻ b : ℝ, ∫⁻ y : ℝ, ENNReal.ofReal (ρs (1 / ((n : ℝ) + 1)) (y - b)) * ‖g b‖ₑ := by
              have hm1 : Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (ρs (1 / ((n : ℝ) + 1)) (p.1 - p.2))) :=
                ENNReal.measurable_ofReal.comp ((ρs_contDiff hε).continuous.comp (continuous_fst.sub continuous_snd)).measurable
              have hm2 : AEMeasurable (fun p : ℝ × ℝ => ‖g p.2‖ₑ) (volume.prod volume) :=
                hg.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
              exact lintegral_lintegral_swap (hm1.aemeasurable.mul hm2)
          _ = ∫⁻ b : ℝ, ‖g b‖ₑ := by
              refine lintegral_congr fun b => ?_
              have hm_y : Measurable (fun y : ℝ => ENNReal.ofReal (ρs (1 / ((n : ℝ) + 1)) (y - b))) :=
                ENNReal.measurable_ofReal.comp ((ρs_contDiff hε).continuous.comp (continuous_id.sub continuous_const)).measurable
              rw [lintegral_mul_const _ hm_y]
              have h1 : ∫⁻ y : ℝ, ENNReal.ofReal (ρs (1 / ((n : ℝ) + 1)) (y - b)) = 1 := by
                have hrew2 : (fun y : ℝ => ENNReal.ofReal (ρs (1 / ((n : ℝ) + 1)) (y - b))) =
                    fun y => ENNReal.ofReal (ρs (1 / ((n : ℝ) + 1)) (y + (-b))) := by ext y; ring_nf
                rw [hrew2, lintegral_add_right_eq_self (fun y => ENNReal.ofReal (ρs (1 / ((n : ℝ) + 1)) y)),
                    ← ofReal_integral_eq_lintegral_ofReal (integrable_ρs hε) (Eventually.of_forall (ρs_nonneg hε)),
                    integral_ρs hε, ENNReal.ofReal_one]
              rw [h1, one_mul]
      exact lt_of_le_of_lt hle hg.2
    have hint_diff : Integrable (fun y : ℝ => |(∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b) - g y|) volume :=
      (hconv_int.sub hg).abs
    dsimp only [Function.comp_def]
    rw [ofReal_integral_eq_lintegral_ofReal hint_diff (Eventually.of_forall fun _ => abs_nonneg _)]
    refine lintegral_congr fun y => ?_
    rw [← ofReal_norm, Real.norm_eq_abs]
  have hsum : Tendsto (fun n : ℕ =>
      (∫⁻ p in Ioc (0 : ℝ) (3 * (1 / ((n : ℝ) + 1))) ×ˢ Set.univ, ‖u_x p‖ₑ) +
      (∫⁻ y : ℝ, ‖(∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b) - g y‖ₑ)) atTop (𝓝 0) := by
    simpa [add_zero] using hpart1.add hpart2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => bot_le) (fun n => ?_)
  have hε : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  calc ∫⁻ y : ℝ, ‖moll2D u (1 / ((n : ℝ) + 1)) (0, y) - g y‖ₑ
      ≤ ∫⁻ y : ℝ, (‖moll2D u (1 / ((n : ℝ) + 1)) (0, y) - ∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b‖ₑ +
          ‖(∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b) - g y‖ₑ) := by
        refine lintegral_mono fun y => ?_
        have htri := enorm_add_le
          (moll2D u (1 / ((n : ℝ) + 1)) (0, y) - ∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b)
          ((∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b) - g y)
        simpa [sub_add_sub_cancel] using htri
    _ = (∫⁻ y : ℝ, ‖moll2D u (1 / ((n : ℝ) + 1)) (0, y) - ∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b‖ₑ) +
        (∫⁻ y : ℝ, ‖(∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b) - g y‖ₑ) := by
        have hm_moll : AEStronglyMeasurable (fun y : ℝ => ∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b) volume := by
          have hrew : (fun y : ℝ => ∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b) =
              fun y => ∫ z : ℝ, ρs (1 / ((n : ℝ) + 1)) z * g (y + z) := by
            ext y
            have h1 : (fun b : ℝ => ρs (1 / ((n : ℝ) + 1)) (y - b) * g b) =
                fun b => ρs (1 / ((n : ℝ) + 1)) (b - y) * g b := by
              ext b; rw [← ρs_even, neg_sub]
            rw [h1]
            simpa [add_sub_cancel_left] using (integral_add_left_eq_self (fun b => ρs (1 / ((n : ℝ) + 1)) (b - y) * g b) y).symm
          rw [hrew]
          exact (((ρs_contDiff hε).continuous.comp continuous_snd).aestronglyMeasurable.mul
            (hg.aestronglyMeasurable.comp_quasiMeasurePreserving
              (Measure.quasiMeasurePreserving_fst.comp (measurePreserving_add_prod volume volume).quasiMeasurePreserving))).integral_prod_right'
        have h1m : AEMeasurable (fun y : ℝ => ‖moll2D u (1 / ((n : ℝ) + 1)) (0, y) -
            ∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b‖ₑ) volume :=
          (((moll2D_continuous hε hu).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.sub hm_moll).enorm
        have h2m : AEMeasurable (fun y : ℝ => ‖(∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b) - g y‖ₑ) volume :=
          (hm_moll.sub hg.aestronglyMeasurable).enorm
        exact lintegral_add_left' h1m _
    _ ≤ (∫⁻ p in Ioc (0 : ℝ) (3 * (1 / ((n : ℝ) + 1))) ×ˢ Set.univ, ‖u_x p‖ₑ) +
        (∫⁻ y : ℝ, ‖(∫ b : ℝ, ρs (1 / ((n : ℝ) + 1)) (y - b) * g b) - g y‖ₑ) :=
        add_le_add (hbound hε) le_rfl

/-- Direct trace theorem: if `InW21WithTrace u g`, then `InB111 g`. -/
theorem inW21WithTrace_imp_inB111 {u : ℝ × ℝ → ℝ} {g : ℝ → ℝ}
    (h : InW21WithTrace u g) : InB111 g := by
  rcases h with ⟨hu, hg, u_x, u_y, u_xx, u_xy, u_yy, hux, huy, huxx, _, huyy, htrace, hint⟩
  refine ⟨hg, ?_⟩
  -- For each ε > 0, w_ε := moll2D u ε satisfies the smooth direct trace bound
  have hsmooth : ∀ {ε : ℝ} (hε : 0 < ε),
      ∫⁻ h in Ioi (0 : ℝ),
        (∫⁻ y : ℝ, ‖moll2D u ε (0, y + h) - 2 * moll2D u ε (0, y) + moll2D u ε (0, y - h)‖ₑ) /
          ENNReal.ofReal (h ^ 2) ≤
      8 * (∫⁻ p in halfPlane, ‖u_xx p‖ₑ) + 5 * (∫⁻ p in halfPlane, ‖u_yy p‖ₑ) := by
    intro ε hε
    have hx1 : ∀ y x, x ≥ 0 → HasDerivAt (fun t => moll2D u ε (t, y)) (moll2D u_x ε (x, y)) x := by
      intro y x hx
      have hraw := moll2D_hasDerivAt_x_raw hε hu x y
      refine hraw.congr_deriv ?_
      have hid := htrace (mollKernel ε x y) (mollKernel_contDiff hε x y) (mollKernel_hasCompactSupport hε x y)
      have hg0 : ∫ b : ℝ, g b * mollKernel ε x y (0, b) = 0 := by
        have h0 : ∀ b : ℝ, g b * mollKernel ε x y (0, b) = 0 := fun b => by
          unfold mollKernel
          have hge : ε / 2 ≤ |x + 2 * ε - 0| := by rw [abs_of_pos (by linarith)]; linarith
          rw [ρs_eq_zero_of_abs_ge hε hge, zero_mul, mul_zero]
        simp [h0]
      have hlhs : ∫ q in halfPlane, u q * partialX (mollKernel ε x y) q =
          -(∫ q in halfPlane, deriv (ρs ε) (x + 2 * ε - q.1) * ρs ε (y - q.2) * u q) := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        dsimp only; rw [mollKernel_partialX hε x y q]; ring
      have hrhs : ∫ q in halfPlane, u_x q * mollKernel ε x y q = moll2D u_x ε (x, y) := by
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        unfold mollKernel; ring
      rw [hlhs, hrhs, hg0, sub_zero] at hid
      linarith
    have hx2 : ∀ y x, x ≥ 0 → HasDerivAt (fun t => moll2D u_x ε (t, y)) (moll2D u_xx ε (x, y)) x := by
      intro y x hx
      have hraw := moll2D_hasDerivAt_x_raw hε hux x y
      refine hraw.congr_deriv ?_
      have hid := (hint (mollKernel ε x y) (mollKernel_contDiff hε x y)
        (mollKernel_hasCompactSupport hε x y) (mollKernel_tsupport_subset_halfPlane hε hx)).2.1
      have hlhs : ∫ q in halfPlane, u_x q * partialX (mollKernel ε x y) q =
          -(∫ q in halfPlane, deriv (ρs ε) (x + 2 * ε - q.1) * ρs ε (y - q.2) * u_x q) := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        dsimp only; rw [mollKernel_partialX hε x y q]; ring
      have hrhs : ∫ q in halfPlane, u_xx q * mollKernel ε x y q = moll2D u_xx ε (x, y) := by
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        unfold mollKernel; ring
      rw [hlhs, hrhs] at hid
      linarith
    have hy1 : ∀ x > 0, ∀ y, HasDerivAt (fun t => moll2D u ε (x, t)) (moll2D u_y ε (x, y)) y := by
      intro x hx y
      have hraw := moll2D_hasDerivAt_y_raw hε hu x y
      refine hraw.congr_deriv ?_
      have hid := (hint (mollKernel ε x y) (mollKernel_contDiff hε x y)
        (mollKernel_hasCompactSupport hε x y) (mollKernel_tsupport_subset_halfPlane hε hx.le)).1
      have hlhs : ∫ q in halfPlane, u q * partialY (mollKernel ε x y) q =
          -(∫ q in halfPlane, ρs ε (x + 2 * ε - q.1) * deriv (ρs ε) (y - q.2) * u q) := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        dsimp only; rw [mollKernel_partialY hε x y q]; ring
      have hrhs : ∫ q in halfPlane, u_y q * mollKernel ε x y q = moll2D u_y ε (x, y) := by
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        unfold mollKernel; ring
      rw [hlhs, hrhs] at hid
      linarith
    have hy2 : ∀ x > 0, ∀ y, HasDerivAt (fun t => moll2D u_y ε (x, t)) (moll2D u_yy ε (x, y)) y := by
      intro x hx y
      have hraw := moll2D_hasDerivAt_y_raw hε huy x y
      refine hraw.congr_deriv ?_
      have hid := (hint (mollKernel ε x y) (mollKernel_contDiff hε x y)
        (mollKernel_hasCompactSupport hε x y) (mollKernel_tsupport_subset_halfPlane hε hx.le)).2.2.2.2
      have hlhs : ∫ q in halfPlane, u_y q * partialY (mollKernel ε x y) q =
          -(∫ q in halfPlane, ρs ε (x + 2 * ε - q.1) * deriv (ρs ε) (y - q.2) * u_y q) := by
        rw [← integral_neg]
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        dsimp only; rw [mollKernel_partialY hε x y q]; ring
      have hrhs : ∫ q in halfPlane, u_yy q * mollKernel ε x y q = moll2D u_yy ε (x, y) := by
        refine integral_congr_ae (Eventually.of_forall fun q => ?_)
        unfold mollKernel; ring
      rw [hlhs, hrhs] at hid
      linarith
    have hsb := smooth_direct_trace_bound hx1 hx2 hy1 hy2
      (fun y => ((moll2D_continuous hε hux).comp (continuous_id.prodMk continuous_const)).continuousOn)
      (moll2D_continuous hε huxx)
      (fun x _ => (moll2D_continuous hε huy).comp (continuous_const.prodMk continuous_id))
      (moll2D_continuous hε huyy)
      (moll2D_continuous hε hu)
    calc ∫⁻ h in Ioi (0 : ℝ),
          (∫⁻ y : ℝ, ‖moll2D u ε (0, y + h) - 2 * moll2D u ε (0, y) + moll2D u ε (0, y - h)‖ₑ) /
            ENNReal.ofReal (h ^ 2)
        ≤ 8 * (∫⁻ p in halfPlane, ‖moll2D u_xx ε p‖ₑ) + 5 * (∫⁻ p in halfPlane, ‖moll2D u_yy ε p‖ₑ) := hsb
      _ ≤ 8 * (∫⁻ p in halfPlane, ‖u_xx p‖ₑ) + 5 * (∫⁻ p in halfPlane, ‖u_yy p‖ₑ) :=
          add_le_add (mul_le_mul' le_rfl (moll2D_lintegral_le hε huxx))
            (mul_le_mul' le_rfl (moll2D_lintegral_le hε huyy))
  -- Apply Fatou's lemma along ε_n = 1 / (n + 1)
  let εs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let F : ℕ → ℝ → ℝ≥0∞ := fun n h =>
    (∫⁻ y : ℝ, ‖moll2D u (εs n) (0, y + h) - 2 * moll2D u (εs n) (0, y) + moll2D u (εs n) (0, y - h)‖ₑ) /
      ENNReal.ofReal (h ^ 2)
  have hconv := moll2D_trace_tendsto hu hg hux htrace
  have hpoint_liminf : ∀ h ∈ Ioi (0 : ℝ),
      (∫⁻ y : ℝ, ‖g (y + h) - 2 * g y + g (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2) ≤
        liminf (fun n => F n h) atTop := by
    intro h hh
    have hstep : ∀ n : ℕ,
        ∫⁻ y : ℝ, ‖g (y + h) - 2 * g y + g (y - h)‖ₑ ≤
          (∫⁻ y : ℝ, ‖moll2D u (εs n) (0, y + h) - 2 * moll2D u (εs n) (0, y) + moll2D u (εs n) (0, y - h)‖ₑ) +
          4 * (∫⁻ y : ℝ, ‖moll2D u (εs n) (0, y) - g y‖ₑ) := by
      intro n
      have hε : 0 < εs n := by positivity
      set d : ℝ → ℝ := fun y => moll2D u (εs n) (0, y) - g y
      have hmd : AEMeasurable (fun y => ‖d y‖ₑ) volume :=
        (((moll2D_continuous hε hu).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.sub
          hg.aestronglyMeasurable).enorm
      have hmw : AEMeasurable (fun y =>
          ‖moll2D u (εs n) (0, y + h) - 2 * moll2D u (εs n) (0, y) + moll2D u (εs n) (0, y - h)‖ₑ) volume :=
        ((((moll2D_continuous hε hu).comp (continuous_const.prodMk (continuous_id.add continuous_const))).sub
          (((moll2D_continuous hε hu).comp (continuous_const.prodMk continuous_id)).const_mul 2)).add
          ((moll2D_continuous hε hu).comp (continuous_const.prodMk (continuous_id.sub continuous_const)))).measurable.enorm.aemeasurable
      calc ∫⁻ y : ℝ, ‖g (y + h) - 2 * g y + g (y - h)‖ₑ
          ≤ ∫⁻ y : ℝ, (‖moll2D u (εs n) (0, y + h) - 2 * moll2D u (εs n) (0, y) + moll2D u (εs n) (0, y - h)‖ₑ +
              ‖d (y + h)‖ₑ + 2 * ‖d y‖ₑ + ‖d (y - h)‖ₑ) := by
            refine lintegral_mono fun y => ?_
            have hdecomp : g (y + h) - 2 * g y + g (y - h) =
                (moll2D u (εs n) (0, y + h) - 2 * moll2D u (εs n) (0, y) + moll2D u (εs n) (0, y - h)) +
                (-d (y + h)) + 2 * d y + (-d (y - h)) := by
              simp only [d]; ring
            rw [hdecomp]
            have h1 := enorm_add_le
              ((moll2D u (εs n) (0, y + h) - 2 * moll2D u (εs n) (0, y) + moll2D u (εs n) (0, y - h)) +
                (-d (y + h)) + 2 * d y) (-d (y - h))
            have h2 := enorm_add_le
              ((moll2D u (εs n) (0, y + h) - 2 * moll2D u (εs n) (0, y) + moll2D u (εs n) (0, y - h)) +
                (-d (y + h))) (2 * d y)
            have h3 := enorm_add_le
              (moll2D u (εs n) (0, y + h) - 2 * moll2D u (εs n) (0, y) + moll2D u (εs n) (0, y - h)) (-d (y + h))
            rw [enorm_neg] at h1 h3
            rw [enorm_mul] at h2
            have h2e : ‖(2 : ℝ)‖ₑ = 2 := by
              rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
            rw [h2e] at h2
            exact h1.trans (add_le_add (h2.trans (add_le_add h3 le_rfl)) le_rfl)
        _ = (∫⁻ y : ℝ, ‖moll2D u (εs n) (0, y + h) - 2 * moll2D u (εs n) (0, y) + moll2D u (εs n) (0, y - h)‖ₑ) +
            (∫⁻ y : ℝ, ‖d (y + h)‖ₑ) + (2 * ∫⁻ y : ℝ, ‖d y‖ₑ) + (∫⁻ y : ℝ, ‖d (y - h)‖ₑ) := by
            have hmd1 : AEMeasurable (fun y => ‖d (y + h)‖ₑ) volume :=
              hmd.comp_quasiMeasurePreserving (measurePreserving_add_right volume h).quasiMeasurePreserving
            have hmd2 : AEMeasurable (fun y => 2 * ‖d y‖ₑ) volume := hmd.const_mul 2
            rw [lintegral_add_left' (f := fun y => ‖moll2D u (εs n) (0, y + h) - 2 * moll2D u (εs n) (0, y) + moll2D u (εs n) (0, y - h)‖ₑ + ‖d (y + h)‖ₑ + 2 * ‖d y‖ₑ) ((hmw.add hmd1).add hmd2),
                lintegral_add_left' (f := fun y => ‖moll2D u (εs n) (0, y + h) - 2 * moll2D u (εs n) (0, y) + moll2D u (εs n) (0, y - h)‖ₑ + ‖d (y + h)‖ₑ) (hmw.add hmd1),
                lintegral_add_left' (f := fun y => ‖moll2D u (εs n) (0, y + h) - 2 * moll2D u (εs n) (0, y) + moll2D u (εs n) (0, y - h)‖ₑ) hmw,
                lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]
        _ = (∫⁻ y : ℝ, ‖moll2D u (εs n) (0, y + h) - 2 * moll2D u (εs n) (0, y) + moll2D u (εs n) (0, y - h)‖ₑ) +
            4 * (∫⁻ y : ℝ, ‖d y‖ₑ) := by
            have htr1 : ∫⁻ y : ℝ, ‖d (y + h)‖ₑ = ∫⁻ y : ℝ, ‖d y‖ₑ :=
              lintegral_add_right_eq_self (fun y => ‖d y‖ₑ) h
            have htr2 : ∫⁻ y : ℝ, ‖d (y - h)‖ₑ = ∫⁻ y : ℝ, ‖d y‖ₑ := by
              have hrew : (fun y : ℝ => ‖d (y - h)‖ₑ) = fun y => ‖d (y + (-h))‖ₑ := by ext y; ring_nf
              rw [hrew]; exact lintegral_add_right_eq_self (fun y => ‖d y‖ₑ) (-h)
            rw [htr1, htr2]; ring
    have hdiv : ∀ n : ℕ,
        (∫⁻ y : ℝ, ‖g (y + h) - 2 * g y + g (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2) ≤
          F n h + (4 * (∫⁻ y : ℝ, ‖moll2D u (εs n) (0, y) - g y‖ₑ)) / ENNReal.ofReal (h ^ 2) := by
      intro n
      calc (∫⁻ y : ℝ, ‖g (y + h) - 2 * g y + g (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2)
          ≤ ((∫⁻ y : ℝ, ‖moll2D u (εs n) (0, y + h) - 2 * moll2D u (εs n) (0, y) + moll2D u (εs n) (0, y - h)‖ₑ) +
              4 * (∫⁻ y : ℝ, ‖moll2D u (εs n) (0, y) - g y‖ₑ)) / ENNReal.ofReal (h ^ 2) :=
            ENNReal.div_le_div_right (hstep n) _
        _ = F n h + (4 * (∫⁻ y : ℝ, ‖moll2D u (εs n) (0, y) - g y‖ₑ)) / ENNReal.ofReal (h ^ 2) :=
            ENNReal.add_div
    have herr_lim : Tendsto (fun n : ℕ =>
        (4 * (∫⁻ y : ℝ, ‖moll2D u (εs n) (0, y) - g y‖ₑ)) / ENNReal.ofReal (h ^ 2)) atTop (𝓝 0) := by
      have h4 : Tendsto (fun n : ℕ => 4 * ∫⁻ y : ℝ, ‖moll2D u (εs n) (0, y) - g y‖ₑ) atTop (𝓝 0) := by
        have := ENNReal.Tendsto.const_mul hconv (Or.inr (ENNReal.ofNat_ne_top (n := 4)))
        simpa [εs, mul_zero] using this
      have hne0 : ENNReal.ofReal (h ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hh)).ne'
      simp_rw [div_eq_mul_inv]
      have := ENNReal.Tendsto.mul_const h4 (Or.inr (ENNReal.inv_ne_top.mpr hne0))
      simpa [zero_mul] using this
    refine ENNReal.le_of_forall_pos_le_add fun δ hδ hfin => ?_
    have hev : ∀ᶠ n : ℕ in atTop,
        (4 * (∫⁻ y : ℝ, ‖moll2D u (εs n) (0, y) - g y‖ₑ)) / ENNReal.ofReal (h ^ 2) ≤ (δ : ℝ≥0∞) :=
      herr_lim.eventually (Iic_mem_nhds (ENNReal.coe_pos.mpr hδ))
    have hle_ev : ∀ᶠ n : ℕ in atTop,
        (∫⁻ y : ℝ, ‖g (y + h) - 2 * g y + g (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2) ≤ F n h + (δ : ℝ≥0∞) :=
      hev.mono fun n hn => (hdiv n).trans (add_le_add le_rfl hn)
    obtain ⟨N, hN⟩ := eventually_atTop.mp hle_ev
    have hinf : (∫⁻ y : ℝ, ‖g (y + h) - 2 * g y + g (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2) ≤
        (⨅ m ≥ N, F m h) + (δ : ℝ≥0∞) := by
      rw [ENNReal.iInf_add]
      refine le_iInf fun m => ?_
      rw [ENNReal.iInf_add]
      exact le_iInf fun hm => hN m hm
    refine hinf.trans (add_le_add ?_ le_rfl)
    rw [liminf_eq_iSup_iInf_of_nat]
    exact le_iSup (fun n => ⨅ m ≥ n, F m h) N
  have hmF : ∀ n : ℕ, Measurable (F n) := by
    intro n
    have hε : 0 < εs n := by positivity
    have hc : Continuous (fun p : ℝ × ℝ =>
        moll2D u (εs n) (0, p.2 + p.1) - 2 * moll2D u (εs n) (0, p.2) + moll2D u (εs n) (0, p.2 - p.1)) :=
      (((moll2D_continuous hε hu).comp (continuous_const.prodMk (continuous_snd.add continuous_fst))).sub
        (((moll2D_continuous hε hu).comp (continuous_const.prodMk continuous_snd)).const_mul 2)).add
        ((moll2D_continuous hε hu).comp (continuous_const.prodMk (continuous_snd.sub continuous_fst)))
    exact (hc.measurable.enorm.lintegral_prod_right').div
      (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2))
  have hfatou : ∫⁻ h in Ioi (0 : ℝ),
      (∫⁻ y : ℝ, ‖g (y + h) - 2 * g y + g (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2) ≤
      8 * (∫⁻ p in halfPlane, ‖u_xx p‖ₑ) + 5 * (∫⁻ p in halfPlane, ‖u_yy p‖ₑ) := by
    calc ∫⁻ h in Ioi (0 : ℝ),
          (∫⁻ y : ℝ, ‖g (y + h) - 2 * g y + g (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2)
        ≤ ∫⁻ h in Ioi (0 : ℝ), liminf (fun n => F n h) atTop :=
          setLIntegral_mono' measurableSet_Ioi hpoint_liminf
      _ ≤ liminf (fun n => ∫⁻ h in Ioi (0 : ℝ), F n h) atTop :=
          lintegral_liminf_le hmF
      _ ≤ 8 * (∫⁻ p in halfPlane, ‖u_xx p‖ₑ) + 5 * (∫⁻ p in halfPlane, ‖u_yy p‖ₑ) := by
          refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
          obtain ⟨n, hn⟩ := hb.exists
          exact hn.trans (hsmooth (show 0 < εs n by positivity))
  exact lt_of_le_of_lt hfatou (ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top ENNReal.ofNat_lt_top huxx.2, ENNReal.mul_lt_top ENNReal.ofNat_lt_top huyy.2⟩)



/-! ### Section 3a: Double Mollifier `ρt = ρ * ρ`, Factorization Identities & Besov Kernel Bound -/

lemma contDiff_deriv_infty {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) := by
  rw [contDiff_infty]
  intro n
  have h1 : ContDiff ℝ ((n : WithTop ℕ∞) + 1) f := by
    have : (n : WithTop ℕ∞) + 1 = ((n + 1 : ℕ) : WithTop ℕ∞) := by norm_cast
    rw [this]
    exact hf.of_le (WithTop.coe_le_coe.mpr le_top)
  exact (contDiff_succ_iff_deriv.mp h1).2.2

lemma exists_bound_of_hasCompactSupport {f : ℝ → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℝ, |f z| ≤ C := by
  obtain ⟨C, hC⟩ := hs.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun z => ?_⟩
  by_cases hz : z ∈ tsupport f
  · exact (show |f z| ≤ C by simpa [Real.norm_eq_abs] using hC z hz).trans (le_max_left _ _)
  · have h0 : f z = 0 := image_eq_zero_of_notMem_tsupport hz
    rw [h0, abs_zero]
    exact le_max_right _ _

lemma integral_neg_eq_self' (f : ℝ → ℝ) : ∫ x : ℝ, f (-x) = ∫ x : ℝ, f x := by
  have h := Measure.integral_comp_mul_left f (-1 : ℝ)
  simpa [neg_one_mul] using h

lemma integral_sub_left_eq_self' (f : ℝ → ℝ) (z : ℝ) : ∫ x : ℝ, f (z - x) = ∫ x : ℝ, f x := by
  have h1 : (fun x : ℝ => f (z - x)) = fun x => f (z + (-x)) := by ext x; ring_nf
  rw [h1, integral_neg_eq_self' (fun x => f (z + x)), integral_add_left_eq_self f z]

lemma quasiMeasurePreserving_mul_left' {a : ℝ} (ha : a ≠ 0) :
    Measure.QuasiMeasurePreserving (fun z : ℝ => a * z) volume volume :=
  ⟨measurable_const_mul a, by rw [Real.map_volume_mul_left ha]; exact Measure.smul_absolutelyContinuous⟩

/-- Double mollifier `ρ̃(z) = (ρ * ρ)(z)`, even, smooth, supported in `[-1, 1]`, integral `1`. -/
noncomputable def ρt (z : ℝ) : ℝ := ∫ w : ℝ, ρ (z - w) * ρ w

lemma ρt_nonneg (z : ℝ) : 0 ≤ ρt z :=
  integral_nonneg fun _ => mul_nonneg (ρ_nonneg _) (ρ_nonneg _)

lemma ρt_even (z : ℝ) : ρt (-z) = ρt z := by
  unfold ρt
  rw [← integral_neg_eq_self' (fun w => ρ (-z - w) * ρ w)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only; have h1 : -z - -w = -(z - w) := by ring
  rw [h1, ρ_even, ρ_even]

lemma ρt_eq_zero_of_abs_ge {z : ℝ} (hz : 1 ≤ |z|) : ρt z = 0 := by
  unfold ρt
  have h0 : ∀ w : ℝ, ρ (z - w) * ρ w = 0 := fun w => by
    by_cases hw : 1 / 2 ≤ |w|
    · rw [ρ_eq_zero_of_abs_ge hw, mul_zero]
    · push Not at hw
      have hzw : 1 / 2 ≤ |z - w| := by
        have htri : |z| ≤ |z - w| + |w| := by
          have := abs_add_le (z - w) w
          simpa [sub_add_cancel] using this
        linarith
      rw [ρ_eq_zero_of_abs_ge hzw, zero_mul]
  simp [h0]

lemma ρt_hasCompactSupport : HasCompactSupport ρt := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
  intro z hz
  by_contra hnot
  apply hz
  have hge : 1 ≤ |z| := by
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  exact ρt_eq_zero_of_abs_ge hge

/-- General differentiation under the integral sign for convolutions `z ↦ ∫ w, K (z - w) * H w`. -/
lemma conv_hasDerivAt {K H : ℝ → ℝ}
    (hK : ContDiff ℝ ∞ K) (hKsupp : HasCompactSupport K) (hH : Integrable H volume) (z : ℝ) :
    HasDerivAt (fun t => ∫ w : ℝ, K (t - w) * H w) (∫ w : ℝ, deriv K (z - w) * H w) z := by
  obtain ⟨M, _, hM⟩ := exists_bound_of_hasCompactSupport hK.continuous hKsupp
  have hKd : ContDiff ℝ ∞ (deriv K) := contDiff_deriv_infty hK
  obtain ⟨D, _, hD⟩ := exists_bound_of_hasCompactSupport hKd.continuous hKsupp.deriv
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (F := fun t w => K (t - w) * H w)
    (F' := fun t w => deriv K (t - w) * H w)
    (x₀ := z) (s := Metric.ball z 1) (Metric.ball_mem_nhds z one_pos)
    (bound := fun w => D * ‖H w‖)
    (Eventually.of_forall fun t =>
      (hK.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hH.aestronglyMeasurable)
    ((hH.norm.const_mul M).mono'
      ((hK.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hH.aestronglyMeasurable)
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)))
    ((hKd.continuous.comp (continuous_const.sub continuous_id)).aestronglyMeasurable.mul hH.aestronglyMeasurable)
    (Eventually.of_forall fun w t _ => by
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hD _) (abs_nonneg _))
    (hH.norm.const_mul D)
    (Eventually.of_forall fun w t _ => by
      have hd1 : HasDerivAt (fun s => s - w) 1 t := by simpa using (hasDerivAt_id t).sub_const w
      have hd2 : HasDerivAt (fun s => K (s - w)) (deriv K (t - w)) t := by
        simpa [Function.comp_def] using (hK.differentiable (by simp)).differentiableAt.hasDerivAt.comp t hd1
      exact hd2.mul_const _)
  exact h.2

lemma conv_contDiff {K H : ℝ → ℝ}
    (hK : ContDiff ℝ ∞ K) (hKsupp : HasCompactSupport K) (hH : Integrable H volume) :
    ContDiff ℝ ∞ (fun z => ∫ w : ℝ, K (z - w) * H w) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing K with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun z => (conv_hasDerivAt hK hKsupp hH z).continuousAt
  | succ m hm =>
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun z => (conv_hasDerivAt hK hKsupp hH z).differentiableAt, fun h => by simp at h, ?_⟩
    have hdeq : deriv (fun z => ∫ w : ℝ, K (z - w) * H w) = fun z => ∫ w : ℝ, deriv K (z - w) * H w := by
      ext z; exact (conv_hasDerivAt hK hKsupp hH z).deriv
    rw [hdeq]
    exact hm (contDiff_deriv_infty hK) hKsupp.deriv

lemma ρt_contDiff : ContDiff ℝ ∞ ρt :=
  conv_contDiff ρ_contDiff ρ_hasCompactSupport integrable_ρ

lemma integrable_ρt : Integrable ρt volume :=
  ρt_contDiff.continuous.integrable_of_hasCompactSupport ρt_hasCompactSupport

lemma integral_ρt : ∫ z : ℝ, ρt z = 1 := by
  unfold ρt
  have hprod : Integrable (fun p : ℝ × ℝ => ρ (p.1 - p.2) * ρ p.2) (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => ρ (p.1 - p.2) * ρ p.2) (volume.prod volume) :=
      ((ρ_contDiff.continuous.comp (continuous_fst.sub continuous_snd)).mul
        (ρ_contDiff.continuous.comp continuous_snd)).aestronglyMeasurable
    refine ⟨hm, ?_⟩
    change ∫⁻ p : ℝ × ℝ, ‖ρ (p.1 - p.2) * ρ p.2‖ₑ ∂(volume.prod volume) < ⊤
    rw [lintegral_prod_symm _ hm.enorm]
    have hinner : ∀ w : ℝ, ∫⁻ z : ℝ, ‖ρ (z - w) * ρ w‖ₑ = ‖ρ w‖ₑ := fun w => by
      have heq : (fun z : ℝ => ‖ρ (z - w) * ρ w‖ₑ) = fun z => ENNReal.ofReal (ρ (z - w)) * ‖ρ w‖ₑ := by
        ext z; rw [enorm_mul, ← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (ρ_nonneg _)]
      rw [heq]
      have hm_z : Measurable (fun z : ℝ => ENNReal.ofReal (ρ (z - w))) :=
        ENNReal.measurable_ofReal.comp (ρ_contDiff.continuous.comp (continuous_id.sub continuous_const)).measurable
      rw [lintegral_mul_const _ hm_z]
      have h1 : ∫⁻ z : ℝ, ENNReal.ofReal (ρ (z - w)) = 1 := by
        have hrew : (fun z : ℝ => ENNReal.ofReal (ρ (z - w))) = fun z => ENNReal.ofReal (ρ (z + (-w))) := by
          ext z; ring_nf
        rw [hrew, lintegral_add_right_eq_self (fun z => ENNReal.ofReal (ρ z)),
            ← ofReal_integral_eq_lintegral_ofReal integrable_ρ (Eventually.of_forall ρ_nonneg),
            integral_ρ, ENNReal.ofReal_one]
      rw [h1, one_mul]
    simp_rw [hinner]
    exact integrable_ρ.2
  rw [integral_integral_swap hprod]
  have hinner : ∀ w : ℝ, (∫ z : ℝ, ρ (z - w) * ρ w) = ρ w := fun w => by
    rw [integral_mul_const]
    have hrew : (fun z : ℝ => ρ (z - w)) = fun z => ρ (z + (-w)) := by ext z; ring_nf
    rw [hrew, integral_add_right_eq_self ρ (-w), integral_ρ, one_mul]
  simp_rw [hinner]
  exact integral_ρ

/-- Even kernel `ψ(z) = -(z * ρ(z))'` with compact support in `[-1/2, 1/2]` and integral `0`. -/
noncomputable def ψ (z : ℝ) : ℝ := -deriv (fun t => t * ρ t) z

lemma ψ_contDiff : ContDiff ℝ ∞ ψ :=
  (contDiff_deriv_infty (contDiff_id.mul ρ_contDiff)).neg

lemma ψ_hasCompactSupport : HasCompactSupport ψ :=
  (ρ_hasCompactSupport.mul_left).deriv.neg

lemma ψ_eq_zero_of_abs_ge {z : ℝ} (hz : 1 / 2 ≤ |z|) : ψ z = 0 := by
  have hgt_zero : ∀ t : ℝ, 1 / 2 < |t| → ψ t = 0 := fun t ht => by
    have hev : (fun s => s * ρ s) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {s : ℝ | 1 / 2 < |s|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds ht] with s hs
      rw [ρ_eq_zero_of_abs_ge hs.le, mul_zero]
    simp [ψ, hev.deriv_eq]
  by_cases hgt : 1 / 2 < |z|
  · exact hgt_zero z hgt
  · have heq : |z| = 1 / 2 := le_antisymm (not_lt.mp hgt) hz
    have hlim : Tendsto ψ (𝓝 z) (𝓝 (ψ z)) := ψ_contDiff.continuous.continuousAt
    have hseq : ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 z) ∧ ∀ n, 1 / 2 < |u n| := by
      rcases le_or_gt 0 z with hz0 | hz0
      · refine ⟨fun n => z + 1 / ((n : ℝ) + 1), ?_, fun n => ?_⟩
        · have := (tendsto_const_nhds (x := z)).add tendsto_one_div_add_atTop_nhds_zero_nat
          simpa [add_zero] using this
        · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          rw [abs_of_pos (by linarith)]
          rw [abs_of_nonneg hz0] at heq; linarith
      · refine ⟨fun n => z - 1 / ((n : ℝ) + 1), ?_, fun n => ?_⟩
        · have := (tendsto_const_nhds (x := z)).sub tendsto_one_div_add_atTop_nhds_zero_nat
          simpa [sub_zero] using this
        · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          rw [abs_of_neg (by linarith)]
          rw [abs_of_neg hz0] at heq; linarith
    obtain ⟨u, hu, hgt_u⟩ := hseq
    have h0 : Tendsto (fun n => ψ (u n)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun n => (hgt_zero (u n) (hgt_u n)).symm
    exact tendsto_nhds_unique (hlim.comp hu) h0

lemma ψ_even (z : ℝ) : ψ (-z) = ψ z := by
  unfold ψ
  have hodd : ∀ t : ℝ, (-t) * ρ (-t) = -(t * ρ t) := fun t => by rw [ρ_even]; ring
  have hd : HasDerivAt (fun t => t * ρ t) (deriv (fun t => t * ρ t) (-z)) (-z) :=
    ((contDiff_id.mul ρ_contDiff).differentiable (by simp)).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (fun t => (-t) * ρ (-t)) (deriv (fun t => t * ρ t) (-z) * (-1)) z := by
    simpa [Function.comp_def] using hd.comp z (hasDerivAt_neg z)
  have hcomp2 : HasDerivAt (fun t => -(t * ρ t)) (-(deriv (fun t => t * ρ t) z)) z :=
    (((contDiff_id.mul ρ_contDiff).differentiable (by simp)).differentiableAt.hasDerivAt).neg
  have heq : (fun t => (-t) * ρ (-t)) = fun t => -(t * ρ t) := funext hodd
  rw [heq] at hcomp
  have := hcomp.unique hcomp2
  linarith

lemma integral_ψ : ∫ z : ℝ, ψ z = 0 := by
  unfold ψ
  have hcd : ContDiff ℝ 1 (fun t => t * ρ t) := (contDiff_id.mul ρ_contDiff).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [integral_neg, integral_deriv_eq_zero_of_hasCompactSupport hcd (ρ_hasCompactSupport.mul_left), neg_zero]

/-- `ψ̃(z) = -(z * ρ̃(z))'` satisfies the exact factorization `ψ̃ = 2 * (ψ * ρ)` and `ψ̃' = 2 * (ρ' * ψ)`. -/
noncomputable def ψt (z : ℝ) : ℝ := -deriv (fun t => t * ρt t) z

lemma mul_ρt_eq_two_conv (z : ℝ) : z * ρt z = 2 * ∫ w : ℝ, ((z - w) * ρ (z - w)) * ρ w := by
  unfold ρt
  rw [← integral_const_mul]
  have hint1 : Integrable (fun w : ℝ => (z - w) * ρ (z - w) * ρ w) volume := by
    have hc : Continuous (fun w : ℝ => (z - w) * ρ (z - w) * ρ w) :=
      ((continuous_const.sub continuous_id).mul (ρ_contDiff.continuous.comp (continuous_const.sub continuous_id))).mul
        ρ_contDiff.continuous
    exact hc.integrable_of_hasCompactSupport ρ_hasCompactSupport.mul_left
  have hint2 : Integrable (fun w : ℝ => ρ (z - w) * (w * ρ w)) volume := by
    have hc : Continuous (fun w : ℝ => ρ (z - w) * (w * ρ w)) :=
      (ρ_contDiff.continuous.comp (continuous_const.sub continuous_id)).mul (continuous_id.mul ρ_contDiff.continuous)
    exact hc.integrable_of_hasCompactSupport (ρ_hasCompactSupport.mul_left).mul_left
  have hsplit : (∫ w : ℝ, z * (ρ (z - w) * ρ w)) =
      (∫ w : ℝ, (z - w) * ρ (z - w) * ρ w) + (∫ w : ℝ, ρ (z - w) * (w * ρ w)) := by
    rw [← integral_add hint1 hint2]
    refine integral_congr_ae (Eventually.of_forall fun w => by ring)
  have hsymm : (∫ w : ℝ, ρ (z - w) * (w * ρ w)) = ∫ w : ℝ, (z - w) * ρ (z - w) * ρ w := by
    rw [← integral_sub_left_eq_self' (fun w : ℝ => ρ (z - w) * (w * ρ w)) z]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    have hsub : z - (z - w) = w := by ring
    rw [hsub]; ring
  rw [hsplit, hsymm]; ring

lemma ψt_eq_two_conv (z : ℝ) : ψt z = 2 * ∫ w : ℝ, ψ (z - w) * ρ w := by
  unfold ψt
  have heq : (fun t => t * ρt t) = fun t => 2 * ∫ w : ℝ, ((t - w) * ρ (t - w)) * ρ w :=
    funext mul_ρt_eq_two_conv
  rw [heq]
  have hd := (conv_hasDerivAt (contDiff_id.mul ρ_contDiff) (ρ_hasCompactSupport.mul_left) integrable_ρ z).const_mul 2
  have hd' : HasDerivAt (fun t => 2 * ∫ w : ℝ, ((t - w) * ρ (t - w)) * ρ w)
      (2 * ∫ w : ℝ, deriv (fun t => t * ρ t) (z - w) * ρ w) z := by
    simpa [id_eq] using hd
  rw [hd'.deriv]
  have hneg : (∫ w : ℝ, deriv (fun t => t * ρ t) (z - w) * ρ w) = -(∫ w : ℝ, ψ (z - w) * ρ w) := by
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    unfold ψ; ring
  rw [hneg]; ring

lemma ψt_eq_two_conv_swap (z : ℝ) : ψt z = 2 * ∫ w : ℝ, ρ (z - w) * ψ w := by
  rw [ψt_eq_two_conv]
  congr 1
  rw [← integral_sub_left_eq_self' (fun w : ℝ => ψ (z - w) * ρ w) z]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only
  have hsub : z - (z - w) = w := by ring
  rw [hsub, mul_comm]

lemma ψt_contDiff : ContDiff ℝ ∞ ψt :=
  (contDiff_deriv_infty (contDiff_id.mul ρt_contDiff)).neg

lemma ψt_hasCompactSupport : HasCompactSupport ψt :=
  (ρt_hasCompactSupport.mul_left).deriv.neg

lemma deriv_ψt_eq_two_conv (z : ℝ) : deriv ψt z = 2 * ∫ w : ℝ, deriv ρ (z - w) * ψ w := by
  have heq : ψt = fun t => 2 * ∫ w : ℝ, ρ (t - w) * ψ w := funext ψt_eq_two_conv_swap
  rw [heq]
  have hψint : Integrable ψ volume := ψ_contDiff.continuous.integrable_of_hasCompactSupport ψ_hasCompactSupport
  have hd := (conv_hasDerivAt ρ_contDiff ρ_hasCompactSupport hψint z).const_mul 2
  exact hd.deriv

lemma ψt_even (z : ℝ) : ψt (-z) = ψt z := by
  rw [ψt_eq_two_conv, ψt_eq_two_conv]
  congr 1
  rw [← integral_neg_eq_self' (fun w => ψ (-z - w) * ρ w)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  dsimp only; have h1 : -z - -w = -(z - w) := by ring
  rw [h1, ψ_even, ρ_even]

lemma integral_ψt : ∫ z : ℝ, ψt z = 0 := by
  unfold ψt
  have hcd : ContDiff ℝ 1 (fun t => t * ρt t) := (contDiff_id.mul ρt_contDiff).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [integral_neg, integral_deriv_eq_zero_of_hasCompactSupport hcd (ρt_hasCompactSupport.mul_left), neg_zero]

/-- Even kernel `θ̃(z) = -2 * ψ̃(z) - z * ψ̃'(z)` governing `v_{xx}`, supported in `[-1, 1]`, integral `0`. -/
noncomputable def θt (z : ℝ) : ℝ := -2 * ψt z - z * deriv ψt z

lemma θt_contDiff : ContDiff ℝ ∞ θt :=
  (contDiff_const.mul ψt_contDiff).sub (contDiff_id.mul (contDiff_deriv_infty ψt_contDiff))

lemma θt_even (z : ℝ) : θt (-z) = θt z := by
  unfold θt
  rw [ψt_even]
  have hd : HasDerivAt ψt (deriv ψt (-z)) (-z) :=
    (ψt_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
  have hcomp : HasDerivAt (fun t => ψt (-t)) (deriv ψt (-z) * (-1)) z := by
    simpa [Function.comp_def] using hd.comp z (hasDerivAt_neg z)
  have heq : (fun t => ψt (-t)) = ψt := funext ψt_even
  rw [heq] at hcomp
  have hder : deriv ψt (-z) * (-1) = deriv ψt z :=
    hcomp.unique ((ψt_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt)
  have hder' : deriv ψt (-z) = -deriv ψt z := by linarith
  rw [hder']; ring

lemma θt_eq_zero_of_abs_ge {z : ℝ} (hz : 1 ≤ |z|) : θt z = 0 := by
  have hψ0 : ∀ t : ℝ, 1 < |t| → ψt t = 0 := fun t ht => by
    have hev : (fun s => s * ρt s) =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {s : ℝ | 1 < |s|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds ht] with s hs
      rw [ρt_eq_zero_of_abs_ge hs.le, mul_zero]
    simp [ψt, hev.deriv_eq]
  have hθ0 : ∀ t : ℝ, 1 < |t| → θt t = 0 := fun t ht => by
    have hev : ψt =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
      have hopen : IsOpen {s : ℝ | 1 < |s|} := isOpen_lt continuous_const continuous_abs
      filter_upwards [hopen.mem_nhds ht] with s hs
      exact hψ0 s hs
    simp [θt, hψ0 t ht, hev.deriv_eq]
  by_cases hgt : 1 < |z|
  · exact hθ0 z hgt
  · have heq : |z| = 1 := le_antisymm (not_lt.mp hgt) hz
    have hlim : Tendsto θt (𝓝 z) (𝓝 (θt z)) := θt_contDiff.continuous.continuousAt
    have hseq : ∃ u : ℕ → ℝ, Tendsto u atTop (𝓝 z) ∧ ∀ n, 1 < |u n| := by
      rcases le_or_gt 0 z with hz0 | hz0
      · refine ⟨fun n => z + 1 / ((n : ℝ) + 1), ?_, fun n => ?_⟩
        · have := (tendsto_const_nhds (x := z)).add tendsto_one_div_add_atTop_nhds_zero_nat
          simpa [add_zero] using this
        · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          rw [abs_of_pos (by linarith)]
          rw [abs_of_nonneg hz0] at heq; linarith
      · refine ⟨fun n => z - 1 / ((n : ℝ) + 1), ?_, fun n => ?_⟩
        · have := (tendsto_const_nhds (x := z)).sub tendsto_one_div_add_atTop_nhds_zero_nat
          simpa [sub_zero] using this
        · have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          rw [abs_of_neg (by linarith)]
          rw [abs_of_neg hz0] at heq; linarith
    obtain ⟨u, hu, hgt_u⟩ := hseq
    have h0 : Tendsto (fun n => θt (u n)) atTop (𝓝 0) :=
      tendsto_const_nhds.congr fun n => (hθ0 (u n) (hgt_u n)).symm
    exact tendsto_nhds_unique (hlim.comp hu) h0

lemma integral_θt : ∫ z : ℝ, θt z = 0 := by
  have heq : θt = fun z => -ψt z - deriv (fun t => t * ψt t) z := by
    ext z
    have hd : HasDerivAt (fun t => t * ψt t) (1 * ψt z + z * deriv ψt z) z :=
      (hasDerivAt_id z).mul ((ψt_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt)
    rw [hd.deriv]; unfold θt; ring
  rw [heq]
  have h1 : Integrable (fun z => -ψt z) volume :=
    (ψt_contDiff.continuous.integrable_of_hasCompactSupport ψt_hasCompactSupport).neg
  have h2 : Integrable (deriv (fun t => t * ψt t)) volume :=
    (contDiff_deriv_infty (contDiff_id.mul ψt_contDiff)).continuous.integrable_of_hasCompactSupport
      (ψt_hasCompactSupport.mul_left).deriv
  rw [integral_sub h1 h2, integral_neg, integral_ψt,
      integral_deriv_eq_zero_of_hasCompactSupport
        (show ContDiff ℝ 1 (fun t => t * ψt t) from (contDiff_id.mul ψt_contDiff).of_le (WithTop.coe_le_coe.mpr le_top)) (ψt_hasCompactSupport.mul_left)]
  ring

/-- Unified Besov `L^1` kernel bound: for any even continuous `K` supported in `[-1, 1]` with `∫ K = 0`,
`∫⁻_{(0,∞) × ℝ} ‖(1/x³) ∫ K((y-w)/x) g(w) dw‖ₑ ≤ (∫⁻_{z ∈ (0,1)} ENNReal.ofReal (z * |K z|)) * [g]_{B^1_{1,1}}`. -/
lemma besov_kernel_lintegral_le {K g : ℝ → ℝ}
    (hKc : Continuous K) (hKeven : ∀ z, K (-z) = K z)
    (hKsupp : ∀ z, 1 ≤ |z| → K z = 0) (hKint : ∫ z : ℝ, K z = 0)
    (hg : Integrable g volume) :
    ∫⁻ p in halfPlane, ‖(∫ w : ℝ, K ((p.2 - w) / p.1) * g w) / p.1 ^ 3‖ₑ ≤
      (∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal (z * |K z|)) *
        (∫⁻ h in Ioi (0 : ℝ), (∫⁻ y : ℝ, ‖g (y + h) - 2 * g y + g (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2)) := by
  have hKcs : HasCompactSupport K := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro z hz; by_contra hnot; apply hz
    have hge : 1 ≤ |z| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact hKsupp z hge
  have hKintable : Integrable K volume := hKc.integrable_of_hasCompactSupport hKcs
  -- For fixed x > 0 and y ∈ ℝ, rewrite (1/x) ∫ K((y-w)/x) g(w) dw = ∫_{z ∈ (0,1)} K(z) (g(y+xz) - 2g(y) + g(y-xz)) dz
  have hrew_inner : ∀ {x : ℝ}, 0 < x → ∀ y : ℝ,
      (∫ w : ℝ, K ((y - w) / x) * g w) / x =
        ∫ z in Ioc (0 : ℝ) 1, K z * (g (y + x * z) - 2 * g y + g (y - x * z)) := by
    intro x hx y
    have hsub1 : (∫ w : ℝ, K ((y - w) / x) * g w) / x = ∫ z : ℝ, K z * g (y - x * z) := by
      rw [← integral_sub_left_eq_self' (fun w => K ((y - w) / x) * g w) y]
      have h2 : (fun w : ℝ => K ((y - (y - w)) / x) * g (y - w)) = fun w => K (w / x) * g (y - w) := by
        ext w; ring_nf
      rw [h2]
      have h3 := Measure.integral_comp_mul_left (fun w : ℝ => K (w / x) * g (y - w)) x
      have h3' : (∫ z : ℝ, K (x * z / x) * g (y - x * z)) = |x|⁻¹ * ∫ w : ℝ, K (w / x) * g (y - w) := by
        simpa [smul_eq_mul] using h3
      have h4 : (fun z : ℝ => K (x * z / x) * g (y - x * z)) = fun z => K z * g (y - x * z) := by
        ext z; rw [mul_div_cancel_left₀ z hx.ne']
      rw [h4, abs_of_pos hx] at h3'
      rw [h3', div_eq_inv_mul]
    rw [hsub1]
    obtain ⟨CK, hCK0, hCK⟩ := exists_bound_of_hasCompactSupport hKc hKcs
    have hint_g1 : Integrable (fun z : ℝ => K z * g (y + x * z)) volume := by
      have hg_shift : Integrable (fun z : ℝ => g (y + x * z)) volume := by
        have h1 := (hg.comp_add_left y).comp_mul_left' hx.ne'
        simpa [Function.comp_def] using h1
      refine (hg_shift.norm.const_mul CK).mono'
        (hKc.aestronglyMeasurable.mul hg_shift.aestronglyMeasurable)
        (Eventually.of_forall fun z => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul_of_nonneg_right (hCK z) (abs_nonneg _))
    have hint_g2 : Integrable (fun z : ℝ => K z * g (y - x * z)) volume := by
      have hrew : (fun z : ℝ => K z * g (y - x * z)) = fun z => (fun t => K t * g (y + x * t)) (-1 * z) := by
        ext z; dsimp only; rw [neg_one_mul, hKeven]; ring_nf
      rw [hrew]; exact hint_g1.comp_mul_left' (by norm_num : (-1 : ℝ) ≠ 0)
    have hint_g0 : Integrable (fun z : ℝ => K z * (2 * g y)) volume :=
      hKintable.mul_const _
    have h2eq : ∫ z : ℝ, K z * (g (y + x * z) - 2 * g y + g (y - x * z)) =
        2 * ∫ z : ℝ, K z * g (y - x * z) := by
      have hsplit : (fun z : ℝ => K z * (g (y + x * z) - 2 * g y + g (y - x * z))) =
          fun z => (K z * g (y + x * z) - K z * (2 * g y)) + K z * g (y - x * z) := by
        ext z; ring
      rw [hsplit]
      have hadd := integral_add (hint_g1.sub hint_g0) hint_g2
      have hsub := integral_sub hint_g1 hint_g0
      dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
      rw [hadd, hsub, integral_mul_const, hKint, zero_mul, sub_zero]
      have hsymm : ∫ z : ℝ, K z * g (y + x * z) = ∫ z : ℝ, K z * g (y - x * z) := by
        rw [← integral_neg_eq_self' (fun z => K z * g (y + x * z))]
        refine integral_congr_ae (Eventually.of_forall fun z => ?_)
        dsimp only; rw [hKeven]; ring_nf
      rw [hsymm]; ring
    have hwhole_int : Integrable (fun z : ℝ => K z * (g (y + x * z) - 2 * g y + g (y - x * z))) volume := by
      have hsplit : (fun z : ℝ => K z * (g (y + x * z) - 2 * g y + g (y - x * z))) =
          fun z => (K z * g (y + x * z) - K z * (2 * g y)) + K z * g (y - x * z) := by
        ext z; ring
      rw [hsplit]; exact (hint_g1.sub hint_g0).add hint_g2
    have hsplit0 : ∫ z : ℝ, K z * (g (y + x * z) - 2 * g y + g (y - x * z)) =
        2 * ∫ z in Ioc (0 : ℝ) 1, K z * (g (y + x * z) - 2 * g y + g (y - x * z)) := by
      let F : ℝ → ℝ := fun z => K z * (g (y + x * z) - 2 * g y + g (y - x * z))
      have hFeven : ∀ z, F (-z) = F z := fun z => by
        simp only [F, hKeven]; ring_nf
      have hFsupp : ∀ z, 1 ≤ |z| → F z = 0 := fun z hz => by
        simp only [F, hKsupp z hz, zero_mul]
      have hpos : ∫ z in Ioi (0 : ℝ), F z = ∫ z in Ioc (0 : ℝ) 1, F z := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
        congr 1; ext z
        by_cases hz : z ∈ Ioc (0 : ℝ) 1
        · rw [Set.indicator_of_mem hz, Set.indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz.1)]
        · rw [Set.indicator_of_notMem hz]
          by_cases hz0 : 0 < z
          · rw [Set.indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz0)]
            have h1 : 1 < z := by
              simp only [Set.mem_Ioc, not_and_or, not_le, not_lt] at hz
              rcases hz with h | h
              · linarith
              · exact h
            exact hFsupp z (by rw [abs_of_pos hz0]; exact h1.le)
          · rw [Set.indicator_of_notMem (show z ∉ Ioi (0 : ℝ) from hz0)]
      have hneg : ∫ z in Iio (0 : ℝ), F z = ∫ z in Ioi (0 : ℝ), F z := by
        rw [← integral_indicator measurableSet_Iio, ← integral_indicator measurableSet_Ioi,
            ← integral_neg_eq_self' ((Iio (0 : ℝ)).indicator F)]
        congr 1; ext z
        by_cases hz : 0 < z
        · rw [Set.indicator_of_mem (show -z ∈ Iio (0 : ℝ) by show -z < 0; linarith),
              Set.indicator_of_mem (show z ∈ Ioi (0 : ℝ) from hz), hFeven]
        · rw [Set.indicator_of_notMem (show -z ∉ Iio (0 : ℝ) by show ¬(-z < 0); linarith),
              Set.indicator_of_notMem (show z ∉ Ioi (0 : ℝ) from hz)]
      have hsum : ∫ z : ℝ, F z = (∫ z in Iio (0 : ℝ), F z) + (∫ z in Ioi (0 : ℝ), F z) := by
        have hunion : Iio (0 : ℝ) ∪ Ici (0 : ℝ) = Set.univ := Set.Iio_union_Ici
        have hdisj : Disjoint (Iio (0 : ℝ)) (Ici (0 : ℝ)) := Set.Iio_disjoint_Ici le_rfl
        rw [← setIntegral_univ, ← hunion,
            setIntegral_union hdisj measurableSet_Ici hwhole_int.integrableOn hwhole_int.integrableOn,
            setIntegral_congr_set Ioi_ae_eq_Ici.symm]
      change ∫ z : ℝ, F z = 2 * ∫ z in Ioc (0 : ℝ) 1, F z
      rw [hsum, hneg, hpos]; ring
    linarith
  have hpoint : ∀ p ∈ halfPlane,
      ‖(∫ w : ℝ, K ((p.2 - w) / p.1) * g w) / p.1 ^ 3‖ₑ ≤
        ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal |K z| * (‖g (p.2 + p.1 * z) - 2 * g p.2 + g (p.2 - p.1 * z)‖ₑ / ENNReal.ofReal (p.1 ^ 2)) := by
    intro p hp
    have hx : 0 < p.1 := hp.1
    have hpow : (∫ w : ℝ, K ((p.2 - w) / p.1) * g w) / p.1 ^ 3 =
        ((∫ w : ℝ, K ((p.2 - w) / p.1) * g w) / p.1) / p.1 ^ 2 := by
      field_simp [hx.ne']
    have hinv : ‖(p.1 ^ 2)⁻¹‖ₑ = (ENNReal.ofReal (p.1 ^ 2))⁻¹ := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (sq_pos_of_pos hx)),
          ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hx)]
    rw [hpow, hrew_inner hx p.2, div_eq_mul_inv, enorm_mul, hinv, ← div_eq_mul_inv]
    calc ‖∫ z in Ioc (0 : ℝ) 1, K z * (g (p.2 + p.1 * z) - 2 * g p.2 + g (p.2 - p.1 * z))‖ₑ / ENNReal.ofReal (p.1 ^ 2)
        ≤ (∫⁻ z in Ioc (0 : ℝ) 1, ‖K z * (g (p.2 + p.1 * z) - 2 * g p.2 + g (p.2 - p.1 * z))‖ₑ) / ENNReal.ofReal (p.1 ^ 2) :=
          ENNReal.div_le_div_right (enorm_integral_le_lintegral_enorm _) _
      _ = ∫⁻ z in Ioc (0 : ℝ) 1, ‖K z * (g (p.2 + p.1 * z) - 2 * g p.2 + g (p.2 - p.1 * z))‖ₑ / ENNReal.ofReal (p.1 ^ 2) := by
          simp_rw [div_eq_mul_inv]
          exact (lintegral_mul_const'' _ (by
            have hg1 : AEMeasurable (fun z : ℝ => g (p.2 + p.1 * z)) (volume.restrict (Ioc 0 1)) := by
              have hq : Measure.QuasiMeasurePreserving (fun z : ℝ => p.2 + p.1 * z) volume volume :=
                (measurePreserving_add_left volume p.2).quasiMeasurePreserving.comp
                  (quasiMeasurePreserving_mul_left' hx.ne')
              exact (hg.aestronglyMeasurable.comp_quasiMeasurePreserving hq).aemeasurable.restrict
            have hg2 : AEMeasurable (fun z : ℝ => g (p.2 - p.1 * z)) (volume.restrict (Ioc 0 1)) := by
              have hq : Measure.QuasiMeasurePreserving (fun z : ℝ => p.2 - p.1 * z) volume volume := by
                have hrew : (fun z : ℝ => p.2 - p.1 * z) = fun z => p.2 + (-p.1) * z := by ext z; ring
                rw [hrew]
                exact (measurePreserving_add_left volume p.2).quasiMeasurePreserving.comp
                  (quasiMeasurePreserving_mul_left' (neg_ne_zero.mpr hx.ne'))
              exact (hg.aestronglyMeasurable.comp_quasiMeasurePreserving hq).aemeasurable.restrict
            exact (hKc.aemeasurable.restrict.mul ((hg1.sub aemeasurable_const).add hg2)).enorm)).symm
      _ = ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal |K z| * (‖g (p.2 + p.1 * z) - 2 * g p.2 + g (p.2 - p.1 * z)‖ₑ / ENNReal.ofReal (p.1 ^ 2)) := by
          refine lintegral_congr fun z => ?_
          rw [enorm_mul, ← ofReal_norm, Real.norm_eq_abs, mul_div_assoc]
  let g' := hg.aestronglyMeasurable.mk g
  have hg'_m : Measurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg'_ae : g =ᵐ[volume] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hpoint' : ∀ᵐ p ∂volume.restrict halfPlane,
      ‖(∫ w : ℝ, K ((p.2 - w) / p.1) * g w) / p.1 ^ 3‖ₑ ≤
        ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal |K z| * (‖g' (p.2 + p.1 * z) - 2 * g' p.2 + g' (p.2 - p.1 * z)‖ₑ / ENNReal.ofReal (p.1 ^ 2)) := by
    rw [halfPlane, ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)]
    have hprod_ae : ∀ᵐ p : ℝ × ℝ ∂volume, g p.2 = g' p.2 :=
      Measure.quasiMeasurePreserving_snd.ae hg'_ae
    filter_upwards [hprod_ae] with p hp2 hp
    have hx : 0 < p.1 := hp.1
    refine (hpoint p hp).trans_eq ?_
    refine lintegral_congr_ae ?_
    have hq1 : Measure.QuasiMeasurePreserving (fun z : ℝ => p.2 + p.1 * z) volume volume :=
      (measurePreserving_add_left volume p.2).quasiMeasurePreserving.comp
        (quasiMeasurePreserving_mul_left' hx.ne')
    have hq2 : Measure.QuasiMeasurePreserving (fun z : ℝ => p.2 - p.1 * z) volume volume := by
      have hrew : (fun z : ℝ => p.2 - p.1 * z) = fun z => p.2 + (-p.1) * z := by ext z; ring
      rw [hrew]
      exact (measurePreserving_add_left volume p.2).quasiMeasurePreserving.comp
        (quasiMeasurePreserving_mul_left' (neg_ne_zero.mpr hx.ne'))
    filter_upwards [ae_restrict_of_ae (hq1.ae hg'_ae), ae_restrict_of_ae (hq2.ae hg'_ae)] with z hz1 hz2
    rw [hz1, hp2, hz2]
  calc ∫⁻ p in halfPlane, ‖(∫ w : ℝ, K ((p.2 - w) / p.1) * g w) / p.1 ^ 3‖ₑ
      ≤ ∫⁻ p in halfPlane, ∫⁻ z in Ioc (0 : ℝ) 1,
          ENNReal.ofReal |K z| * (‖g' (p.2 + p.1 * z) - 2 * g' p.2 + g' (p.2 - p.1 * z)‖ₑ / ENNReal.ofReal (p.1 ^ 2)) :=
        lintegral_mono_ae hpoint'
    _ = ∫⁻ z in Ioc (0 : ℝ) 1, ∫⁻ p in halfPlane,
          ENNReal.ofReal |K z| * (‖g' (p.2 + p.1 * z) - 2 * g' p.2 + g' (p.2 - p.1 * z)‖ₑ / ENNReal.ofReal (p.1 ^ 2)) := by
        have hm : Measurable (fun r : (ℝ × ℝ) × ℝ =>
            ENNReal.ofReal |K r.2| * (‖g' (r.1.2 + r.1.1 * r.2) - 2 * g' r.1.2 + g' (r.1.2 - r.1.1 * r.2)‖ₑ / ENNReal.ofReal (r.1.1 ^ 2))) := by
          refine (ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (hKc.measurable.comp measurable_snd))).mul ?_
          refine Measurable.div ?_ (ENNReal.measurable_ofReal.comp ((measurable_fst.comp measurable_fst).pow_const 2))
          have hm1 : Measurable (fun r : (ℝ × ℝ) × ℝ => g' (r.1.2 + r.1.1 * r.2)) :=
            hg'_m.comp ((measurable_snd.comp measurable_fst).add ((measurable_fst.comp measurable_fst).mul measurable_snd))
          have hm2 : Measurable (fun r : (ℝ × ℝ) × ℝ => g' r.1.2) :=
            hg'_m.comp (measurable_snd.comp measurable_fst)
          have hm3 : Measurable (fun r : (ℝ × ℝ) × ℝ => g' (r.1.2 - r.1.1 * r.2)) :=
            hg'_m.comp ((measurable_snd.comp measurable_fst).sub ((measurable_fst.comp measurable_fst).mul measurable_snd))
          exact ((hm1.sub (measurable_const.mul hm2)).add hm3).enorm
        exact lintegral_lintegral_swap hm.aemeasurable
    _ = ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal (z * |K z|) *
          (∫⁻ h in Ioi (0 : ℝ), (∫⁻ y : ℝ, ‖g (y + h) - 2 * g y + g (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2)) := by
        refine setLIntegral_congr_fun measurableSet_Ioc fun z hz => ?_
        have hz0 : 0 < z := hz.1
        rw [halfPlane, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
        have hm_p : Measurable (fun p : ℝ × ℝ =>
            ENNReal.ofReal |K z| * (‖g' (p.2 + p.1 * z) - 2 * g' p.2 + g' (p.2 - p.1 * z)‖ₑ / ENNReal.ofReal (p.1 ^ 2))) := by
          refine measurable_const.mul (Measurable.div ?_ (ENNReal.measurable_ofReal.comp (measurable_fst.pow_const 2)))
          exact (((hg'_m.comp (measurable_snd.add (measurable_fst.mul measurable_const))).sub
            (measurable_const.mul (hg'_m.comp measurable_snd))).add
            (hg'_m.comp (measurable_snd.sub (measurable_fst.mul measurable_const)))).enorm
        rw [lintegral_prod _ hm_p.aemeasurable]
        have hinner_x : ∀ x : ℝ, (∫⁻ y : ℝ, ENNReal.ofReal |K z| *
              (‖g' (y + x * z) - 2 * g' y + g' (y - x * z)‖ₑ / ENNReal.ofReal (x ^ 2))) =
            ENNReal.ofReal |K z| * ((∫⁻ y : ℝ, ‖g (y + x * z) - 2 * g y + g (y - x * z)‖ₑ) / ENNReal.ofReal (x ^ 2)) := by
          intro x
          have hm_num : Measurable (fun y : ℝ => ‖g' (y + x * z) - 2 * g' y + g' (y - x * z)‖ₑ) :=
            (((hg'_m.comp (measurable_id.add measurable_const)).sub
              (measurable_const.mul hg'_m)).add
              (hg'_m.comp (measurable_id.sub measurable_const))).enorm
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          simp_rw [div_eq_mul_inv]
          rw [lintegral_mul_const _ hm_num]
          congr 1
          refine lintegral_congr_ae ?_
          have h1 : ∀ᵐ y : ℝ ∂volume, g (y + x * z) = g' (y + x * z) :=
            (measurePreserving_add_right volume (x * z)).quasiMeasurePreserving.ae hg'_ae
          have h2 : ∀ᵐ y : ℝ ∂volume, g (y - x * z) = g' (y - x * z) := by
            have hrew : (fun y : ℝ => y - x * z) = fun y => y + (-(x * z)) := by ext y; ring
            have hq : Measure.QuasiMeasurePreserving (fun y : ℝ => y - x * z) volume volume := by
              rw [hrew]; exact (measurePreserving_add_right volume (-(x * z))).quasiMeasurePreserving
            exact hq.ae hg'_ae
          filter_upwards [h1, hg'_ae, h2] with y hy1 hy0 hy2
          rw [hy1, hy0, hy2]
        simp_rw [hinner_x]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        have hsub_z : (∫⁻ x in Ioi (0 : ℝ), (∫⁻ y : ℝ, ‖g (y + x * z) - 2 * g y + g (y - x * z)‖ₑ) / ENNReal.ofReal (x ^ 2)) =
            ENNReal.ofReal z * ∫⁻ h in Ioi (0 : ℝ), (∫⁻ y : ℝ, ‖g (y + h) - 2 * g y + g (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2) := by
          let Φ : ℝ → ℝ≥0∞ := fun h => (∫⁻ y : ℝ, ‖g' (y + h) - 2 * g' y + g' (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2)
          have hΦ_eq : ∀ h : ℝ, Φ h = (∫⁻ y : ℝ, ‖g (y + h) - 2 * g y + g (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2) := by
            intro h
            dsimp only [Φ]
            congr 1
            refine lintegral_congr_ae ?_
            have h1 := (measurePreserving_add_right volume h).quasiMeasurePreserving.ae hg'_ae
            have h2 : ∀ᵐ y : ℝ ∂volume, g (y - h) = g' (y - h) := by
              have hrew : (fun y : ℝ => y - h) = fun y => y + (-h) := by ext y; ring
              have hq : Measure.QuasiMeasurePreserving (fun y : ℝ => y - h) volume volume := by
                rw [hrew]; exact (measurePreserving_add_right volume (-h)).quasiMeasurePreserving
              exact hq.ae hg'_ae
            filter_upwards [h1, hg'_ae, h2] with y hy1 hy0 hy2
            rw [hy1, hy0, hy2]
          have hmΦ : Measurable Φ := by
            have hm2 : Measurable (fun p : ℝ × ℝ => ‖g' (p.2 + p.1) - 2 * g' p.2 + g' (p.2 - p.1)‖ₑ) :=
              (((hg'_m.comp (measurable_snd.add measurable_fst)).sub
                (measurable_const.mul (hg'_m.comp measurable_snd))).add
                (hg'_m.comp (measurable_snd.sub measurable_fst))).enorm
            exact (hm2.lintegral_prod_right').div (ENNReal.measurable_ofReal.comp (measurable_id.pow_const 2))
          have hscale : ∀ x ∈ Ioi (0 : ℝ),
              (∫⁻ y : ℝ, ‖g (y + x * z) - 2 * g y + g (y - x * z)‖ₑ) / ENNReal.ofReal (x ^ 2) =
                ENNReal.ofReal (z ^ 2) * Φ (x * z) := by
            intro x hx
            rw [hΦ_eq (x * z), mul_div_assoc', div_eq_mul_inv, div_eq_mul_inv, mul_comm (ENNReal.ofReal (z ^ 2))]
            rw [mul_assoc]
            congr 1
            have hsq : (x * z) ^ 2 = x ^ 2 * z ^ 2 := by ring
            rw [hsq, ENNReal.ofReal_mul (sq_nonneg x), ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hx)).ne')
                (Or.inl ENNReal.ofReal_ne_top), ← mul_assoc, mul_comm (ENNReal.ofReal (z ^ 2)), mul_assoc,
                ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hz0)).ne' ENNReal.ofReal_ne_top, mul_one]
          rw [setLIntegral_congr_fun measurableSet_Ioi hscale,
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          have hcov : ∫⁻ x in Ioi (0 : ℝ), Φ (x * z) = ENNReal.ofReal z⁻¹ * ∫⁻ h in Ioi (0 : ℝ), Φ h := by
            have h1 : ∫⁻ x in Ioi (0 : ℝ), Φ (x * z) = ∫⁻ x : ℝ, (Ioi (0 : ℝ)).indicator Φ (z * x) := by
              rw [← lintegral_indicator measurableSet_Ioi]
              congr 1; ext x
              by_cases hx : 0 < x
              · have hzx : 0 < z * x := mul_pos hz0 hx
                rw [Set.indicator_of_mem (show x ∈ Ioi (0 : ℝ) from hx),
                    Set.indicator_of_mem (show z * x ∈ Ioi (0 : ℝ) from hzx), mul_comm]
              · have hzx : ¬ (0 < z * x) := fun h => hx (pos_of_mul_pos_right h hz0.le)
                rw [Set.indicator_of_notMem (show x ∉ Ioi (0 : ℝ) from hx),
                    Set.indicator_of_notMem (show z * x ∉ Ioi (0 : ℝ) from hzx)]
            rw [h1, ← lintegral_map (hmΦ.indicator measurableSet_Ioi) (measurable_const_mul z),
                Real.map_volume_mul_left hz0.ne', lintegral_smul_measure]
            simp [abs_of_pos hz0, lintegral_indicator measurableSet_Ioi]
          rw [hcov, ← mul_assoc, ← ENNReal.ofReal_mul (sq_nonneg z),
              show z ^ 2 * z⁻¹ = z by field_simp [hz0.ne']]
          simp_rw [hΦ_eq]
        rw [hsub_z, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm |K z| z]
    _ = (∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal (z * |K z|)) *
          (∫⁻ h in Ioi (0 : ℝ), (∫⁻ y : ℝ, ‖g (y + h) - 2 * g y + g (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2)) := by
        exact lintegral_mul_const _ (ENNReal.measurable_ofReal.comp
          (measurable_id.mul (continuous_abs.measurable.comp hKc.measurable)))



private lemma volume_prod_restrict_univ (s : Set ℝ) :
    (volume.restrict s).prod (volume : Measure ℝ) = volume.restrict (s ×ˢ Set.univ) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

/-! ### Section 3b: Linear Extension Operator & `InB111 g → g ∈ traceImage ∧ InW11 g` -/

/-- Scaled convolution `(1 / x^k) ∫ K((y - w) / x) g(w) dw` on `halfPlane`. -/
noncomputable def scaledConv (K g : ℝ → ℝ) (k : ℕ) (p : ℝ × ℝ) : ℝ :=
  (∫ w : ℝ, K ((p.2 - w) / p.1) * g w) / p.1 ^ k

lemma scaledConv_continuousOn {K g : ℝ → ℝ} (k : ℕ)
    (hK : ContDiff ℝ ∞ K) (hKsupp : HasCompactSupport K) (hg : Integrable g volume) :
    ContinuousOn (scaledConv K g k) halfPlane := by
  obtain ⟨M, _, hM⟩ := exists_bound_of_hasCompactSupport hK.continuous hKsupp
  have hint_cont : ContinuousOn (fun p : ℝ × ℝ => ∫ w : ℝ, K ((p.2 - w) / p.1) * g w) halfPlane := by
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    refine continuous_of_dominated (bound := fun w => M * ‖g w‖) ?_ ?_ (hg.norm.const_mul M) ?_
    · intro p
      have hc : Continuous (fun w : ℝ => K ((p.1.2 - w) / p.1.1)) :=
        hK.continuous.comp ((continuous_const.sub continuous_id).div_const p.1.1)
      exact hc.aestronglyMeasurable.mul hg.aestronglyMeasurable
    · intro p
      refine Eventually.of_forall fun w => ?_
      rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)
    · refine Eventually.of_forall fun w => ?_
      have hdiv : Continuous (fun p : halfPlane => (p.1.2 - w) / p.1.1) :=
        ((continuous_snd.comp continuous_subtype_val).sub continuous_const).div
          (continuous_fst.comp continuous_subtype_val) (fun p => p.2.1.ne')
      exact (hK.continuous.comp hdiv).mul continuous_const
  exact hint_cont.div (continuousOn_fst.pow k) fun p hp => pow_ne_zero k hp.1.ne'

lemma scaledConv_hasDerivAt_y {K g : ℝ → ℝ} (k : ℕ)
    (hK : ContDiff ℝ ∞ K) (hKsupp : HasCompactSupport K) (hg : Integrable g volume)
    {x : ℝ} (hx : 0 < x) (y : ℝ) :
    HasDerivAt (fun t => scaledConv K g k (x, t)) (scaledConv (deriv K) g (k + 1) (x, y)) y := by
  obtain ⟨M, _, hM⟩ := exists_bound_of_hasCompactSupport hK.continuous hKsupp
  have hKd : ContDiff ℝ ∞ (deriv K) := contDiff_deriv_infty hK
  obtain ⟨D, _, hD⟩ := exists_bound_of_hasCompactSupport hKd.continuous hKsupp.deriv
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (F := fun t w => K ((t - w) / x) * g w)
    (F' := fun t w => deriv K ((t - w) / x) * (1 / x) * g w)
    (x₀ := y) (s := Metric.ball y 1) (Metric.ball_mem_nhds y one_pos)
    (bound := fun w => D * (1 / x) * ‖g w‖)
    (Eventually.of_forall fun t =>
      (hK.continuous.comp ((continuous_const.sub continuous_id).div_const x)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    ((hg.norm.const_mul M).mono'
      ((hK.continuous.comp ((continuous_const.sub continuous_id).div_const x)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)))
    (((hKd.continuous.comp ((continuous_const.sub continuous_id).div_const x)).mul continuous_const).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun w t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (one_div_pos.mpr hx)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hD _) (one_div_nonneg.mpr hx.le)) (abs_nonneg _))
    (hg.norm.const_mul (D * (1 / x)))
    (Eventually.of_forall fun w t _ => by
      have hd1 : HasDerivAt (fun s => (s - w) / x) (1 / x) t := by
        simpa using ((hasDerivAt_id t).sub_const w).div_const x
      have hd2 : HasDerivAt (fun s => K ((s - w) / x)) (deriv K ((t - w) / x) * (1 / x)) t := by
        simpa [Function.comp_def] using (hK.differentiable (by simp)).differentiableAt.hasDerivAt.comp t hd1
      exact hd2.mul_const _)
  have hdiv := h.2.div_const (x ^ k)
  refine hdiv.congr_deriv ?_
  unfold scaledConv
  have hpull : (∫ w : ℝ, deriv K ((y - w) / x) * (1 / x) * g w) =
      (1 / x) * ∫ w : ℝ, deriv K ((y - w) / x) * g w := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => by ring)
  rw [hpull, pow_succ]
  field_simp [hx.ne']

lemma scaledConv_hasDerivAt_x {K g : ℝ → ℝ} (k : ℕ)
    (hK : ContDiff ℝ ∞ K) (hKsupp : HasCompactSupport K) (hg : Integrable g volume)
    {x : ℝ} (hx : 0 < x) (y : ℝ) :
    HasDerivAt (fun t => scaledConv K g k (t, y))
      (scaledConv (fun z => -(k : ℝ) * K z - z * deriv K z) g (k + 1) (x, y)) x := by
  obtain ⟨M, _, hM⟩ := exists_bound_of_hasCompactSupport hK.continuous hKsupp
  have hKzd : ContDiff ℝ ∞ (fun z => z * deriv K z) := contDiff_id.mul (contDiff_deriv_infty hK)
  obtain ⟨D, _, hD⟩ := exists_bound_of_hasCompactSupport hKzd.continuous hKsupp.deriv.mul_left
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume)
    (F := fun t w => K ((y - w) / t) * g w)
    (F' := fun t w => -(((y - w) / t) * deriv K ((y - w) / t)) / t * g w)
    (x₀ := x) (s := Metric.ball x (x / 2)) (Metric.ball_mem_nhds x (half_pos hx))
    (bound := fun w => (D / (x / 2)) * ‖g w‖)
    (Eventually.of_forall fun t =>
      (hK.continuous.comp ((continuous_const.sub continuous_id).div_const t)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    ((hg.norm.const_mul M).mono'
      ((hK.continuous.comp ((continuous_const.sub continuous_id).div_const x)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _)))
    ((((hKzd.continuous.comp ((continuous_const.sub continuous_id).div_const x)).neg.div_const x)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
    (Eventually.of_forall fun w t ht => by
      have ht_pos : x / 2 < t := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_neg, abs_of_pos (by linarith : 0 < t)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact (div_le_div_of_nonneg_right (hD ((y - w) / t)) (by linarith)).trans
        (div_le_div_of_nonneg_left (le_trans (abs_nonneg _) (hD 0)) (half_pos hx) ht_pos.le))
    (hg.norm.const_mul (D / (x / 2)))
    (Eventually.of_forall fun w t ht => by
      have ht_pos : 0 < t := by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt] at ht; linarith
      have hd1 : HasDerivAt (fun s => (y - w) / s) (-((y - w) / t ^ 2)) t := by
        have := (hasDerivAt_const t (y - w)).div (hasDerivAt_id t) ht_pos.ne'
        refine this.congr_deriv ?_
        simp only [id_eq]; field_simp [ht_pos.ne']; ring
      have hd2 : HasDerivAt (fun s => K ((y - w) / s)) (deriv K ((y - w) / t) * (-((y - w) / t ^ 2))) t := by
        simpa [Function.comp_def] using (hK.differentiable (by simp)).differentiableAt.hasDerivAt.comp t hd1
      refine (hd2.mul_const (g w)).congr_deriv ?_
      field_simp [ht_pos.ne'])
  have hpow : HasDerivAt (fun t : ℝ => t ^ k) ((k : ℝ) * x ^ (k - 1)) x := by
    simpa using (hasDerivAt_pow k x)
  have hq := h.2.div hpow (pow_ne_zero k hx.ne')
  refine hq.congr_deriv ?_
  unfold scaledConv
  have hint1 : Integrable (fun w : ℝ => K ((y - w) / x) * g w) volume := by
    refine (hg.norm.const_mul M).mono'
      ((hK.continuous.comp ((continuous_const.sub continuous_id).div_const x)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _))
  have hint2 : Integrable (fun w : ℝ => ((y - w) / x) * deriv K ((y - w) / x) * g w) volume := by
    refine (hg.norm.const_mul D).mono'
      ((hKzd.continuous.comp ((continuous_const.sub continuous_id).div_const x)).aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hD _) (abs_nonneg _))
  have hnum : (∫ w : ℝ, (-(k : ℝ) * K ((y - w) / x) - (y - w) / x * deriv K ((y - w) / x)) * g w) =
      -(k : ℝ) * (∫ w : ℝ, K ((y - w) / x) * g w) - ∫ w : ℝ, ((y - w) / x) * deriv K ((y - w) / x) * g w := by
    have hsplit : (fun w : ℝ => (-(k : ℝ) * K ((y - w) / x) - (y - w) / x * deriv K ((y - w) / x)) * g w) =
        fun w => (-(k : ℝ)) * (K ((y - w) / x) * g w) - ((y - w) / x * deriv K ((y - w) / x) * g w) := by
      ext w; ring
    rw [hsplit, integral_sub (hint1.const_mul _) hint2, integral_const_mul]
  have hpull : (∫ w : ℝ, -((y - w) / x * deriv K ((y - w) / x)) / x * g w) =
      -(1 / x) * ∫ w : ℝ, ((y - w) / x) * deriv K ((y - w) / x) * g w := by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun w => by ring)
  rw [hnum, hpull]
  rcases k with _ | m
  · simp; field_simp [hx.ne']
  · simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [hx.ne']; ring

lemma scaledConv_lintegral_y_le {K g : ℝ → ℝ} (k : ℕ) (hk : 1 ≤ k)
    (hK : Continuous K) (hg : Integrable g volume) {x : ℝ} (hx : 0 < x) :
    ∫⁻ y : ℝ, ‖scaledConv K g k (x, y)‖ₑ ≤
      (∫⁻ z : ℝ, ‖K z‖ₑ) * (∫⁻ w : ℝ, ‖g w‖ₑ) / ENNReal.ofReal (x ^ (k - 1)) := by
  have hpoint : ∀ y : ℝ, ‖scaledConv K g k (x, y)‖ₑ ≤
      (∫⁻ w : ℝ, ‖K ((y - w) / x)‖ₑ * ‖g w‖ₑ) / ENNReal.ofReal (x ^ k) := by
    intro y
    unfold scaledConv
    have hinv : ‖(x ^ k)⁻¹‖ₑ = (ENNReal.ofReal (x ^ k))⁻¹ := by
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hx k)),
          ENNReal.ofReal_inv_of_pos (pow_pos hx k)]
    rw [div_eq_mul_inv, enorm_mul, hinv, ← div_eq_mul_inv]
    refine ENNReal.div_le_div_right ((enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun w => ?_)) _
    rw [enorm_mul]
  calc ∫⁻ y : ℝ, ‖scaledConv K g k (x, y)‖ₑ
      ≤ ∫⁻ y : ℝ, (∫⁻ w : ℝ, ‖K ((y - w) / x)‖ₑ * ‖g w‖ₑ) / ENNReal.ofReal (x ^ k) :=
        lintegral_mono hpoint
    _ = (∫⁻ y : ℝ, ∫⁻ w : ℝ, ‖K ((y - w) / x)‖ₑ * ‖g w‖ₑ) / ENNReal.ofReal (x ^ k) := by
        simp_rw [div_eq_mul_inv]
        have hm : AEMeasurable (fun y : ℝ => ∫⁻ w : ℝ, ‖K ((y - w) / x)‖ₑ * ‖g w‖ₑ) volume := by
          have hm1 : Measurable (fun p : ℝ × ℝ => ‖K ((p.1 - p.2) / x)‖ₑ) :=
            (hK.comp ((continuous_fst.sub continuous_snd).div_const x)).measurable.enorm
          have hm2 : AEMeasurable (fun p : ℝ × ℝ => ‖g p.2‖ₑ) (volume.prod volume) :=
            hg.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
          exact (hm1.aemeasurable.mul hm2).lintegral_prod_right'
        exact lintegral_mul_const'' _ hm
    _ = (∫⁻ w : ℝ, ∫⁻ y : ℝ, ‖K ((y - w) / x)‖ₑ * ‖g w‖ₑ) / ENNReal.ofReal (x ^ k) := by
        congr 1
        have hm1 : Measurable (fun p : ℝ × ℝ => ‖K ((p.1 - p.2) / x)‖ₑ) :=
          (hK.comp ((continuous_fst.sub continuous_snd).div_const x)).measurable.enorm
        have hm2 : AEMeasurable (fun p : ℝ × ℝ => ‖g p.2‖ₑ) (volume.prod volume) :=
          hg.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
        exact lintegral_lintegral_swap (hm1.aemeasurable.mul hm2)
    _ = ((ENNReal.ofReal x * ∫⁻ z : ℝ, ‖K z‖ₑ) * ∫⁻ w : ℝ, ‖g w‖ₑ) / ENNReal.ofReal (x ^ k) := by
        congr 1
        have hinner : ∀ w : ℝ, ∫⁻ y : ℝ, ‖K ((y - w) / x)‖ₑ * ‖g w‖ₑ =
            (ENNReal.ofReal x * ∫⁻ z : ℝ, ‖K z‖ₑ) * ‖g w‖ₑ := fun w => by
          have hm_y : Measurable (fun y : ℝ => ‖K ((y - w) / x)‖ₑ) :=
            (hK.comp ((continuous_id.sub continuous_const).div_const x)).measurable.enorm
          rw [lintegral_mul_const _ hm_y]
          congr 1
          have hrew : (fun y : ℝ => ‖K ((y - w) / x)‖ₑ) = fun y => ‖K ((y + (-w)) / x)‖ₑ := by
            ext y; ring_nf
          rw [hrew, lintegral_add_right_eq_self (fun y => ‖K (y / x)‖ₑ) (-w)]
          have hscale : (fun y : ℝ => ‖K (y / x)‖ₑ) = fun y => ‖K (x⁻¹ * y)‖ₑ := by
            ext y; rw [div_eq_inv_mul]
          rw [hscale, ← lintegral_map hK.measurable.enorm (measurable_const_mul x⁻¹),
              Real.map_volume_mul_left (inv_ne_zero hx.ne'), lintegral_smul_measure]
          simp [abs_of_pos hx]
        simp_rw [hinner]
        exact lintegral_const_mul'' _ hg.aestronglyMeasurable.enorm
    _ = (∫⁻ z : ℝ, ‖K z‖ₑ) * (∫⁻ w : ℝ, ‖g w‖ₑ) / ENNReal.ofReal (x ^ (k - 1)) := by
        have hpow : x ^ k = x * x ^ (k - 1) := by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
          simp [pow_succ, mul_comm]
        rw [hpow, ENNReal.ofReal_mul hx.le, div_eq_mul_inv, div_eq_mul_inv,
            ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hx).ne') (Or.inl ENNReal.ofReal_ne_top)]
        have hcancel : ENNReal.ofReal x * (ENNReal.ofReal x)⁻¹ = 1 :=
          ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hx).ne' ENNReal.ofReal_ne_top
        calc ENNReal.ofReal x * (∫⁻ z : ℝ, ‖K z‖ₑ) * (∫⁻ w : ℝ, ‖g w‖ₑ) *
              ((ENNReal.ofReal x)⁻¹ * (ENNReal.ofReal (x ^ (k - 1)))⁻¹)
            = (ENNReal.ofReal x * (ENNReal.ofReal x)⁻¹) *
              ((∫⁻ z : ℝ, ‖K z‖ₑ) * (∫⁻ w : ℝ, ‖g w‖ₑ) * (ENNReal.ofReal (x ^ (k - 1)))⁻¹) := by ring
          _ = (∫⁻ z : ℝ, ‖K z‖ₑ) * (∫⁻ w : ℝ, ‖g w‖ₑ) * (ENNReal.ofReal (x ^ (k - 1)))⁻¹ := by rw [hcancel, one_mul]

/-- `L^1` mollification convergence for the double mollifier `ρt`. -/
lemma tendsto_l1_mollify_ρt {g : ℝ → ℝ} (hg : Integrable g volume) :
    Tendsto (fun ε : ℝ => ∫ y : ℝ, |scaledConv ρt g 1 (ε, y) - g y|) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  have htr := Metric.tendsto_nhds.mp (tendsto_l1_translate hg) (δ / 2) (half_pos hδ)
  rw [Metric.eventually_nhds_iff] at htr
  obtain ⟨r, hr, htr_bound⟩ := htr
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with ε hε_ball hε_pos
  have hε0 : 0 < ε := hε_pos
  have hεr : ε < r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0] at hε_ball; exact hε_ball
  have hrew : ∀ y : ℝ, scaledConv ρt g 1 (ε, y) = ∫ z : ℝ, ρt z * g (y - ε * z) := fun y => by
    unfold scaledConv
    rw [pow_one, ← integral_sub_left_eq_self' (fun w => ρt ((y - w) / ε) * g w) y]
    have h2 : (fun w : ℝ => ρt ((y - (y - w)) / ε) * g (y - w)) = fun w => ρt (w / ε) * g (y - w) := by
      ext w; ring_nf
    rw [h2]
    have h3 := Measure.integral_comp_mul_left (fun w : ℝ => ρt (w / ε) * g (y - w)) ε
    have h3' : (∫ z : ℝ, ρt (ε * z / ε) * g (y - ε * z)) = |ε|⁻¹ * ∫ w : ℝ, ρt (w / ε) * g (y - w) := by
      simpa [smul_eq_mul] using h3
    have h4 : (fun z : ℝ => ρt (ε * z / ε) * g (y - ε * z)) = fun z => ρt z * g (y - ε * z) := by
      ext z; rw [mul_div_cancel_left₀ z hε0.ne']
    rw [h4, abs_of_pos hε0] at h3'
    rw [h3', div_eq_inv_mul]
  have hdiff_le : ∀ y : ℝ, |scaledConv ρt g 1 (ε, y) - g y| ≤ ∫ z : ℝ, ρt z * |g (y - ε * z) - g y| := fun y => by
    rw [hrew y]
    have h1 : g y = ∫ z : ℝ, ρt z * g y := by rw [integral_mul_const, integral_ρt, one_mul]
    have hsub : (∫ z : ℝ, ρt z * g (y - ε * z)) - g y = ∫ z : ℝ, ρt z * (g (y - ε * z) - g y) := by
      obtain ⟨M, _, hM⟩ := exists_bound_of_hasCompactSupport ρt_contDiff.continuous ρt_hasCompactSupport
      have hg_shift : Integrable (fun z : ℝ => g (y - ε * z)) volume := by
        have h1' := (hg.comp_add_left y).comp_mul_left' (neg_ne_zero.mpr hε0.ne')
        have hrew' : (fun z : ℝ => g (y - ε * z)) = fun z => g (y + (-ε) * z) := by ext z; ring_nf
        rw [hrew']; simpa [Function.comp_def] using h1'
      have hi1 : Integrable (fun z : ℝ => ρt z * g (y - ε * z)) volume :=
        (hg_shift.norm.const_mul M).mono'
          (ρt_contDiff.continuous.aestronglyMeasurable.mul hg_shift.aestronglyMeasurable)
          (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hM _) (abs_nonneg _))
      have hi2 : Integrable (fun z : ℝ => ρt z * g y) volume := integrable_ρt.mul_const _
      conv_lhs => rw [h1]
      rw [← integral_sub hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun z => by ring)
    rw [hsub]
    calc |∫ z : ℝ, ρt z * (g (y - ε * z) - g y)|
        ≤ ∫ z : ℝ, |ρt z * (g (y - ε * z) - g y)| := abs_integral_le_integral_abs
      _ = ∫ z : ℝ, ρt z * |g (y - ε * z) - g y| := by
          refine integral_congr_ae (Eventually.of_forall fun z => ?_)
          dsimp only; rw [abs_mul, abs_of_nonneg (ρt_nonneg _)]
  have hint_lhs : Integrable (fun y : ℝ => |scaledConv ρt g 1 (ε, y) - g y|) volume := by
    have hsc_int : Integrable (fun y : ℝ => scaledConv ρt g 1 (ε, y)) volume := by
      have hm : AEStronglyMeasurable (fun y : ℝ => scaledConv ρt g 1 (ε, y)) volume :=
        ((scaledConv_continuousOn 1 ρt_contDiff ρt_hasCompactSupport hg).comp_continuous
          (continuous_const.prodMk continuous_id) (fun y => ⟨hε0, trivial⟩)).aestronglyMeasurable
      refine ⟨hm, ?_⟩
      change ∫⁻ y : ℝ, ‖scaledConv ρt g 1 (ε, y)‖ₑ < ⊤
      have hle := scaledConv_lintegral_y_le 1 le_rfl ρt_contDiff.continuous hg hε0
      simp only [Nat.sub_self, pow_zero, ENNReal.ofReal_one, div_one] at hle
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top integrable_ρt.2 hg.2)
    exact (hsc_int.sub hg).abs
  have hint_prod : Integrable (fun p : ℝ × ℝ => ρt p.2 * |g (p.1 - ε * p.2) - g p.1|) (volume.prod volume) := by
    have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => ρt p.2 * |g (p.1 - ε * p.2) - g p.1|) (volume.prod volume) := by
      have hq1 : Measure.QuasiMeasurePreserving (fun p : ℝ × ℝ => (p.1, -ε * p.2)) (volume.prod volume) (volume.prod volume) := by
        refine ⟨measurable_fst.prodMk (measurable_const.mul measurable_snd), ?_⟩
        have hmap : Measure.map (fun p : ℝ × ℝ => (p.1, -ε * p.2)) (volume.prod volume) =
            volume.prod (Measure.map (fun z : ℝ => -ε * z) volume) := by
          have := Measure.map_prod_map (volume : Measure ℝ) (volume : Measure ℝ) measurable_id (measurable_const_mul (-ε))
          have hfn : Prod.map (id : ℝ → ℝ) (fun z : ℝ => -ε * z) = fun p : ℝ × ℝ => (p.1, -ε * p.2) := by
            ext p <;> rfl
          rw [← hfn]
          simpa [Measure.map_id] using this.symm
        rw [hmap, Real.map_volume_mul_left (neg_ne_zero.mpr hε0.ne'), Measure.prod_smul_right]
        exact Measure.smul_absolutelyContinuous
      have hq : Measure.QuasiMeasurePreserving (fun p : ℝ × ℝ => p.1 - ε * p.2) (volume.prod volume) volume := by
        have hrew : (fun p : ℝ × ℝ => p.1 - ε * p.2) =
            (fun q : ℝ × ℝ => q.1 + q.2) ∘ (fun p : ℝ × ℝ => (p.1, -ε * p.2)) := by
          ext p; simp [sub_eq_add_neg]
        rw [hrew]
        exact (Measure.quasiMeasurePreserving_fst.comp (measurePreserving_add_prod volume volume).quasiMeasurePreserving).comp hq1
      exact (ρt_contDiff.continuous.comp continuous_snd).aestronglyMeasurable.mul
        (continuous_abs.comp_aestronglyMeasurable
          ((hg.aestronglyMeasurable.comp_quasiMeasurePreserving hq).sub
            (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)))
    refine ⟨hm, ?_⟩
    change ∫⁻ p : ℝ × ℝ, ‖ρt p.2 * |g (p.1 - ε * p.2) - g p.1|‖ₑ ∂(volume.prod volume) < ⊤
    rw [lintegral_prod_symm _ hm.enorm]
    have hinner : ∀ z : ℝ, ∫⁻ y : ℝ, ‖ρt z * |g (y - ε * z) - g y|‖ₑ ≤ ‖ρt z‖ₑ * (2 * ∫⁻ y : ℝ, ‖g y‖ₑ) := fun z => by
      have hle : ∀ y : ℝ, ‖ρt z * |g (y - ε * z) - g y|‖ₑ ≤ ‖ρt z‖ₑ * (‖g (y - ε * z)‖ₑ + ‖g y‖ₑ) := fun y => by
        rw [enorm_mul]
        refine mul_le_mul' le_rfl ?_
        have habs : ‖|g (y - ε * z) - g y|‖ₑ = ‖g (y - ε * z) - g y‖ₑ := by
          rw [← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
        rw [habs]; exact enorm_sub_le
      calc ∫⁻ y : ℝ, ‖ρt z * |g (y - ε * z) - g y|‖ₑ
          ≤ ∫⁻ y : ℝ, ‖ρt z‖ₑ * (‖g (y - ε * z)‖ₑ + ‖g y‖ₑ) := lintegral_mono hle
        _ = ‖ρt z‖ₑ * ∫⁻ y : ℝ, (‖g (y - ε * z)‖ₑ + ‖g y‖ₑ) := lintegral_const_mul' _ _ (by simp)
        _ = ‖ρt z‖ₑ * (2 * ∫⁻ y : ℝ, ‖g y‖ₑ) := by
            congr 1
            have h1 : AEMeasurable (fun y : ℝ => ‖g (y - ε * z)‖ₑ) volume := by
              have hrew : (fun y : ℝ => y - ε * z) = fun y => y + (-(ε * z)) := by ext y; ring
              have hq : Measure.QuasiMeasurePreserving (fun y : ℝ => y - ε * z) volume volume := by
                rw [hrew]; exact (measurePreserving_add_right volume (-(ε * z))).quasiMeasurePreserving
              exact hg.aestronglyMeasurable.enorm.comp_quasiMeasurePreserving hq
            rw [lintegral_add_left' h1]
            have htr : ∫⁻ y : ℝ, ‖g (y - ε * z)‖ₑ = ∫⁻ y : ℝ, ‖g y‖ₑ := by
              have hrew : (fun y : ℝ => ‖g (y - ε * z)‖ₑ) = fun y => ‖g (y + (-(ε * z)))‖ₑ := by ext y; ring_nf
              rw [hrew]; exact lintegral_add_right_eq_self (fun y => ‖g y‖ₑ) (-(ε * z))
            rw [htr, two_mul]
    calc ∫⁻ z : ℝ, ∫⁻ y : ℝ, ‖ρt z * |g (y - ε * z) - g y|‖ₑ
        ≤ ∫⁻ z : ℝ, ‖ρt z‖ₑ * (2 * ∫⁻ y : ℝ, ‖g y‖ₑ) := lintegral_mono hinner
      _ = (∫⁻ z : ℝ, ‖ρt z‖ₑ) * (2 * ∫⁻ y : ℝ, ‖g y‖ₑ) := lintegral_mul_const _ ρt_contDiff.continuous.measurable.enorm
      _ < ⊤ := ENNReal.mul_lt_top integrable_ρt.2 (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hg.2)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  calc ∫ y : ℝ, |scaledConv ρt g 1 (ε, y) - g y|
      ≤ ∫ y : ℝ, ∫ z : ℝ, ρt z * |g (y - ε * z) - g y| :=
        integral_mono hint_lhs hint_prod.integral_prod_left hdiff_le
    _ = ∫ z : ℝ, ∫ y : ℝ, ρt z * |g (y - ε * z) - g y| := integral_integral_swap hint_prod
    _ = ∫ z : ℝ, ρt z * ∫ y : ℝ, |g (y - ε * z) - g y| := by
        refine integral_congr_ae (Eventually.of_forall fun z => integral_const_mul _ _)
    _ ≤ ∫ z : ℝ, ρt z * (δ / 2) := by
        refine integral_mono (hint_prod.integral_prod_right.congr (Eventually.of_forall fun z => by dsimp only; exact integral_const_mul _ _))
          (integrable_ρt.mul_const _) fun z => ?_
        by_cases hz : 1 ≤ |z|
        · rw [ρt_eq_zero_of_abs_ge hz, zero_mul, zero_mul]
        · push Not at hz
          have hdist : dist (ε * z) 0 < r := by
            rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hε0]
            nlinarith
          have hbd := htr_bound hdist
          rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hbd
          exact mul_le_mul_of_nonneg_left hbd.le (ρt_nonneg z)
    _ = δ / 2 := by rw [integral_mul_const, integral_ρt, one_mul]
    _ < δ := half_lt_self hδ

/-- Helper: `IntegrableOn` on `halfPlane` from `ContinuousOn` and finite `lintegral` on `halfPlane`. -/
lemma integrableOn_halfPlane_of_lintegral_lt_top {f : ℝ × ℝ → ℝ}
    (hc : ContinuousOn f halfPlane) (hfin : ∫⁻ p in halfPlane, ‖f p‖ₑ < ⊤) :
    IntegrableOn f halfPlane volume :=
  ⟨hc.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ), hfin⟩

/-- Helper: `∫⁻ p in halfPlane, ‖f p‖ₑ < ⊤` when `f` vanishes for `x ≥ 2` and `x ≤ 1` (supported on `[1, 2] × ℝ`). -/
lemma lintegral_scaledConv_Icc_lt_top {K g : ℝ → ℝ} (k : ℕ) (hk : 1 ≤ k)
    (hK : ContDiff ℝ ∞ K) (hKsupp : HasCompactSupport K) (hg : Integrable g volume)
    {c : ℝ → ℝ} (hc : Continuous c) (hcsupp : ∀ x, 0 < x → x ∉ Icc (1 : ℝ) 2 → c x = 0) :
    ∫⁻ p in halfPlane, ‖c p.1 * scaledConv K g k p‖ₑ < ⊤ := by
  obtain ⟨Mc, hMc⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn hc.continuousOn
  have hKint : Integrable K volume := hK.continuous.integrable_of_hasCompactSupport hKsupp
  rw [halfPlane, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ => c p.1 * scaledConv K g k p)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
    rw [volume_prod_restrict_univ]
    exact (((hc.comp continuous_fst).continuousOn).mul
      (scaledConv_continuousOn k hK hKsupp hg)).aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)
  rw [lintegral_prod _ hm.enorm]
  have hinner : ∀ x ∈ Ioi (0 : ℝ), ∫⁻ y : ℝ, ‖c x * scaledConv K g k (x, y)‖ₑ ≤
      (Icc (1 : ℝ) 2).indicator (fun _ => ENNReal.ofReal (max Mc 0) * ((∫⁻ z : ℝ, ‖K z‖ₑ) * (∫⁻ w : ℝ, ‖g w‖ₑ))) x := by
    intro x hx
    by_cases hx12 : x ∈ Icc (1 : ℝ) 2
    · rw [Set.indicator_of_mem hx12]
      have hcx : ‖c x‖ₑ ≤ ENNReal.ofReal (max Mc 0) := by
        rw [← ofReal_norm, Real.norm_eq_abs]
        exact ENNReal.ofReal_le_ofReal ((show |c x| ≤ Mc by simpa [Real.norm_eq_abs] using hMc x hx12).trans (le_max_left _ _))
      calc ∫⁻ y : ℝ, ‖c x * scaledConv K g k (x, y)‖ₑ
          = ∫⁻ y : ℝ, ‖c x‖ₑ * ‖scaledConv K g k (x, y)‖ₑ := lintegral_congr fun y => enorm_mul _ _
        _ = ‖c x‖ₑ * ∫⁻ y : ℝ, ‖scaledConv K g k (x, y)‖ₑ := lintegral_const_mul' _ _ (by simp)
        _ ≤ ENNReal.ofReal (max Mc 0) * ((∫⁻ z : ℝ, ‖K z‖ₑ) * (∫⁻ w : ℝ, ‖g w‖ₑ) / ENNReal.ofReal (x ^ (k - 1))) :=
            mul_le_mul' hcx (scaledConv_lintegral_y_le k hk hK.continuous hg hx)
        _ ≤ ENNReal.ofReal (max Mc 0) * ((∫⁻ z : ℝ, ‖K z‖ₑ) * (∫⁻ w : ℝ, ‖g w‖ₑ)) := by
            refine mul_le_mul' le_rfl ?_
            have h1le : 1 ≤ ENNReal.ofReal (x ^ (k - 1)) := by
              rw [← ENNReal.ofReal_one]
              exact ENNReal.ofReal_le_ofReal (one_le_pow₀ hx12.1)
            exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right' h1le)
    · rw [Set.indicator_of_notMem hx12, hcsupp x hx hx12]
      simp
  calc ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y : ℝ, ‖c x * scaledConv K g k (x, y)‖ₑ
      ≤ ∫⁻ x in Ioi (0 : ℝ), (Icc (1 : ℝ) 2).indicator (fun _ => ENNReal.ofReal (max Mc 0) * ((∫⁻ z : ℝ, ‖K z‖ₑ) * (∫⁻ w : ℝ, ‖g w‖ₑ))) x :=
        setLIntegral_mono' measurableSet_Ioi hinner
    _ ≤ ∫⁻ x : ℝ, (Icc (1 : ℝ) 2).indicator (fun _ => ENNReal.ofReal (max Mc 0) * ((∫⁻ z : ℝ, ‖K z‖ₑ) * (∫⁻ w : ℝ, ‖g w‖ₑ))) x :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal (max Mc 0) * ((∫⁻ z : ℝ, ‖K z‖ₑ) * (∫⁻ w : ℝ, ‖g w‖ₑ)) * volume (Icc (1 : ℝ) 2) := by
        rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
    _ < ⊤ := by
        refine ENNReal.mul_lt_top
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top hKint.2 hg.2)) ?_
        rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top

/-- Converse trace theorem + boundary Sobolev regularity: `InB111 g → g ∈ traceImage ∧ InW11 g`. -/
theorem inB111_imp_trace_and_w11 {g : ℝ → ℝ} (hgB : InB111 g) :
    g ∈ traceImage ∧ InW11 g := by
  rcases hgB with ⟨hg, hB⟩
  -- Define the smooth cutoff linear extension u and its 5 classical partial derivatives on Ω
  let v : ℝ × ℝ → ℝ := scaledConv ρt g 1
  let vx : ℝ × ℝ → ℝ := scaledConv ψt g 2
  let vy : ℝ × ℝ → ℝ := scaledConv (deriv ρt) g 2
  let vxx : ℝ × ℝ → ℝ := scaledConv θt g 3
  let vxy : ℝ × ℝ → ℝ := scaledConv (deriv ψt) g 3
  let vyy : ℝ × ℝ → ℝ := scaledConv (deriv (deriv ρt)) g 3
  let u : ℝ × ℝ → ℝ := fun p => η p.1 * v p
  let u_x : ℝ × ℝ → ℝ := fun p => deriv η p.1 * v p + η p.1 * vx p
  let u_y : ℝ × ℝ → ℝ := fun p => η p.1 * vy p
  let u_xx : ℝ × ℝ → ℝ := fun p => deriv (deriv η) p.1 * v p + 2 * deriv η p.1 * vx p + η p.1 * vxx p
  let u_xy : ℝ × ℝ → ℝ := fun p => deriv η p.1 * vy p + η p.1 * vxy p
  let u_yy : ℝ × ℝ → ℝ := fun p => η p.1 * vyy p
  -- Support lemmas for deriv η and deriv (deriv η) on (0, ∞): both vanish outside [1, 2]
  have hη'_supp : ∀ x : ℝ, 0 < x → x ∉ Icc (1 : ℝ) 2 → deriv η x = 0 := by
    intro x hx hnot
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with h1 | h2
    · have hev : η =ᶠ[𝓝 x] fun _ => (1 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hx, h1⟩] with t ht
        exact η_eq_one_of_abs_le (by rw [abs_of_pos ht.1]; exact ht.2.le)
      rw [hev.deriv_eq, deriv_const]
    · have hev : η =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds h2] with t ht
        exact η_eq_zero_of_abs_ge (by rw [abs_of_pos (by linarith [ht.out])]; exact ht.out.le)
      rw [hev.deriv_eq, deriv_const]
  have hη''_supp : ∀ x : ℝ, 0 < x → x ∉ Icc (1 : ℝ) 2 → deriv (deriv η) x = 0 := by
    intro x hx hnot
    simp only [Set.mem_Icc, not_and_or, not_le] at hnot
    rcases hnot with h1 | h2
    · have hev : deriv η =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hx, h1⟩] with t ht
        exact hη'_supp t ht.1 (fun h => not_lt.mpr h.1 ht.2)
      rw [hev.deriv_eq, deriv_const]
    · have hev : deriv η =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds h2] with t ht
        exact hη'_supp t (by linarith [ht.out]) (fun h => not_lt.mpr h.2 ht.out)
      rw [hev.deriv_eq, deriv_const]
  -- Continuity of u, u_x, u_y, u_xx, u_xy, u_yy on halfPlane
  have hη'cd : ContDiff ℝ ∞ (deriv η) := contDiff_deriv_infty η_contDiff
  have hη''cd : ContDiff ℝ ∞ (deriv (deriv η)) := contDiff_deriv_infty hη'cd
  have hρt'cd : ContDiff ℝ ∞ (deriv ρt) := contDiff_deriv_infty ρt_contDiff
  have hρt''cd : ContDiff ℝ ∞ (deriv (deriv ρt)) := contDiff_deriv_infty hρt'cd
  have hψt'cd : ContDiff ℝ ∞ (deriv ψt) := contDiff_deriv_infty ψt_contDiff
  have hθt_supp : HasCompactSupport θt := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) ?_
    intro z hz; by_contra hnot; apply hz
    have hge : 1 ≤ |z| := by
      simp only [Set.mem_Icc, not_and_or, not_le] at hnot
      rcases hnot with h | h
      · rw [abs_of_neg (by linarith)]; linarith
      · rw [abs_of_pos (by linarith)]; linarith
    exact θt_eq_zero_of_abs_ge hge
  have hcv : ContinuousOn v halfPlane := scaledConv_continuousOn 1 ρt_contDiff ρt_hasCompactSupport hg
  have hcvx : ContinuousOn vx halfPlane := scaledConv_continuousOn 2 ψt_contDiff ψt_hasCompactSupport hg
  have hcvy : ContinuousOn vy halfPlane := scaledConv_continuousOn 2 hρt'cd ρt_hasCompactSupport.deriv hg
  have hcvxx : ContinuousOn vxx halfPlane := scaledConv_continuousOn 3 θt_contDiff hθt_supp hg
  have hcvxy : ContinuousOn vxy halfPlane := scaledConv_continuousOn 3 hψt'cd ψt_hasCompactSupport.deriv hg
  have hcvyy : ContinuousOn vyy halfPlane := scaledConv_continuousOn 3 hρt''cd ρt_hasCompactSupport.deriv.deriv hg
  have hcu : ContinuousOn u halfPlane := (η_contDiff.continuous.comp continuous_fst).continuousOn.mul hcv
  have hcux : ContinuousOn u_x halfPlane :=
    ((hη'cd.continuous.comp continuous_fst).continuousOn.mul hcv).add
      ((η_contDiff.continuous.comp continuous_fst).continuousOn.mul hcvx)
  have hcuy : ContinuousOn u_y halfPlane := (η_contDiff.continuous.comp continuous_fst).continuousOn.mul hcvy
  have hcuxx : ContinuousOn u_xx halfPlane :=
    (((hη''cd.continuous.comp continuous_fst).continuousOn.mul hcv).add
      (((continuous_const.mul (hη'cd.continuous.comp continuous_fst)).continuousOn).mul hcvx)).add
      ((η_contDiff.continuous.comp continuous_fst).continuousOn.mul hcvxx)
  have hcuxy : ContinuousOn u_xy halfPlane :=
    ((hη'cd.continuous.comp continuous_fst).continuousOn.mul hcvy).add
      ((η_contDiff.continuous.comp continuous_fst).continuousOn.mul hcvxy)
  have hcuyy : ContinuousOn u_yy halfPlane := (η_contDiff.continuous.comp continuous_fst).continuousOn.mul hcvyy
  -- Classical partial derivatives on halfPlane
  have hv_dx : ∀ {x : ℝ}, 0 < x → ∀ y : ℝ, HasDerivAt (fun t => v (t, y)) (vx (x, y)) x := by
    intro x hx y
    have h := scaledConv_hasDerivAt_x 1 ρt_contDiff ρt_hasCompactSupport hg hx y
    refine h.congr_deriv ?_
    have hker : (fun z : ℝ => -(1 : ℕ) * ρt z - z * deriv ρt z) = ψt := by
      ext z; unfold ψt
      have hd : HasDerivAt (fun t => t * ρt t) (1 * ρt z + z * deriv ρt z) z :=
        (hasDerivAt_id z).mul ((ρt_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt)
      rw [hd.deriv]; ring
    simp only [Nat.cast_one] at h ⊢
    change scaledConv (fun z => -(1 : ℝ) * ρt z - z * deriv ρt z) g 2 (x, y) = scaledConv ψt g 2 (x, y)
    congr 1; ext z; have := congr_fun hker z; simpa using this
  have hv_dy : ∀ {x : ℝ}, 0 < x → ∀ y : ℝ, HasDerivAt (fun t => v (x, t)) (vy (x, y)) y :=
    fun hx y => scaledConv_hasDerivAt_y 1 ρt_contDiff ρt_hasCompactSupport hg hx y
  have hvx_dx : ∀ {x : ℝ}, 0 < x → ∀ y : ℝ, HasDerivAt (fun t => vx (t, y)) (vxx (x, y)) x := by
    intro x hx y
    have h := scaledConv_hasDerivAt_x 2 ψt_contDiff ψt_hasCompactSupport hg hx y
    refine h.congr_deriv ?_
    change scaledConv (fun z => -((2 : ℕ) : ℝ) * ψt z - z * deriv ψt z) g 3 (x, y) = scaledConv θt g 3 (x, y)
    rfl
  have hvx_dy : ∀ {x : ℝ}, 0 < x → ∀ y : ℝ, HasDerivAt (fun t => vx (x, t)) (vxy (x, y)) y :=
    fun hx y => scaledConv_hasDerivAt_y 2 ψt_contDiff ψt_hasCompactSupport hg hx y
  have hvy_dx : ∀ {x : ℝ}, 0 < x → ∀ y : ℝ, HasDerivAt (fun t => vy (t, y)) (vxy (x, y)) x := by
    intro x hx y
    have h := scaledConv_hasDerivAt_x 2 hρt'cd ρt_hasCompactSupport.deriv hg hx y
    refine h.congr_deriv ?_
    have hker : (fun z : ℝ => -((2 : ℕ) : ℝ) * deriv ρt z - z * deriv (deriv ρt) z) = deriv ψt := by
      ext z
      have hψt_eq : ψt = fun t => -ρt t - t * deriv ρt t := by
        ext t; unfold ψt
        have hd : HasDerivAt (fun s => s * ρt s) (1 * ρt t + t * deriv ρt t) t :=
          (hasDerivAt_id t).mul ((ρt_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt)
        rw [hd.deriv]; ring
      rw [hψt_eq]
      have hd1 : HasDerivAt (fun t => -ρt t) (-deriv ρt z) z :=
        ((ρt_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt).neg
      have hd2 : HasDerivAt (fun t => t * deriv ρt t) (1 * deriv ρt z + z * deriv (deriv ρt) z) z :=
        (hasDerivAt_id z).mul ((hρt'cd.differentiable (by simp)).differentiableAt.hasDerivAt)
      have hdsub : HasDerivAt (fun t => -ρt t - t * deriv ρt t) (-deriv ρt z - (1 * deriv ρt z + z * deriv (deriv ρt) z)) z := hd1.sub hd2
      rw [hdsub.deriv]; norm_num; ring
    change scaledConv (fun z => -((2 : ℕ) : ℝ) * deriv ρt z - z * deriv (deriv ρt) z) g 3 (x, y) =
      scaledConv (deriv ψt) g 3 (x, y)
    rw [hker]
  have hvy_dy : ∀ {x : ℝ}, 0 < x → ∀ y : ℝ, HasDerivAt (fun t => vy (x, t)) (vyy (x, y)) y :=
    fun hx y => scaledConv_hasDerivAt_y 2 hρt'cd ρt_hasCompactSupport.deriv hg hx y
  have hu_dx : ∀ {x : ℝ}, 0 < x → ∀ y : ℝ, HasDerivAt (fun t => u (t, y)) (u_x (x, y)) x := fun {x} hx y =>
    ((η_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt).mul (hv_dx hx y)
  have hu_dy : ∀ {x : ℝ}, 0 < x → ∀ y : ℝ, HasDerivAt (fun t => u (x, t)) (u_y (x, y)) y := fun {x} hx y =>
    (hv_dy hx y).const_mul (η x)
  have hux_dx : ∀ {x : ℝ}, 0 < x → ∀ y : ℝ, HasDerivAt (fun t => u_x (t, y)) (u_xx (x, y)) x := by
    intro x hx y
    have h1 := ((hη'cd.differentiable (by simp)).differentiableAt.hasDerivAt).mul (hv_dx hx y)
    have h2 := ((η_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt).mul (hvx_dx hx y)
    refine (h1.add h2).congr_deriv ?_
    simp only [u_xx]; ring
  have hux_dy : ∀ {x : ℝ}, 0 < x → ∀ y : ℝ, HasDerivAt (fun t => u_x (x, t)) (u_xy (x, y)) y := fun {x} hx y =>
    ((hv_dy hx y).const_mul (deriv η x)).add ((hvx_dy hx y).const_mul (η x))
  have huy_dx : ∀ {x : ℝ}, 0 < x → ∀ y : ℝ, HasDerivAt (fun t => u_y (t, y)) (u_xy (x, y)) x := fun {x} hx y =>
    ((η_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt).mul (hvy_dx hx y)
  have huy_dy : ∀ {x : ℝ}, 0 < x → ∀ y : ℝ, HasDerivAt (fun t => u_y (x, t)) (u_yy (x, y)) y := fun {x} hx y =>
    (hvy_dy hx y).const_mul (η x)
  -- Integrability of vxx, vyy, vxy on halfPlane via besov_kernel_lintegral_le
  have hvxx_l1 : ∫⁻ p in halfPlane, ‖vxx p‖ₑ < ⊤ := by
    have hle := besov_kernel_lintegral_le θt_contDiff.continuous θt_even (fun z hz => θt_eq_zero_of_abs_ge hz) integral_θt hg
    have hKfin : ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal (z * |θt z|) < ⊤ := by
      obtain ⟨C, _, hC⟩ := exists_bound_of_hasCompactSupport θt_contDiff.continuous hθt_supp
      calc ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal (z * |θt z|)
          ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal C :=
            setLIntegral_mono' measurableSet_Ioc fun z hz =>
              ENNReal.ofReal_le_ofReal (by nlinarith [hz.1, hz.2, hC z, abs_nonneg (θt z)])
        _ = ENNReal.ofReal C * volume (Ioc (0 : ℝ) 1) := setLIntegral_const (Ioc (0 : ℝ) 1) _
        _ < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top hKfin hB)
  have hvyy_l1 : ∫⁻ p in halfPlane, ‖vyy p‖ₑ < ⊤ := by
    have hρt''_even : ∀ z, deriv (deriv ρt) (-z) = deriv (deriv ρt) z := by
      have h1 : ∀ z, deriv ρt (-z) = -deriv ρt z := fun z => by
        have hd : HasDerivAt ρt (deriv ρt (-z)) (-z) :=
          (ρt_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt
        have hc : HasDerivAt (fun t => ρt (-t)) (deriv ρt (-z) * (-1)) z := by
          simpa [Function.comp_def] using hd.comp z (hasDerivAt_neg z)
        have heq : (fun t => ρt (-t)) = ρt := funext ρt_even
        rw [heq] at hc
        have := hc.unique ((ρt_contDiff.differentiable (by simp)).differentiableAt.hasDerivAt)
        linarith
      intro z
      have hd : HasDerivAt (deriv ρt) (deriv (deriv ρt) (-z)) (-z) :=
        (hρt'cd.differentiable (by simp)).differentiableAt.hasDerivAt
      have hc : HasDerivAt (fun t => deriv ρt (-t)) (deriv (deriv ρt) (-z) * (-1)) z := by
        simpa [Function.comp_def] using hd.comp z (hasDerivAt_neg z)
      have heq : (fun t => deriv ρt (-t)) = fun t => -deriv ρt t := funext h1
      rw [heq] at hc
      have hc2 : HasDerivAt (fun t => -deriv ρt t) (-deriv (deriv ρt) z) z :=
        ((hρt'cd.differentiable (by simp)).differentiableAt.hasDerivAt).neg
      have := hc.unique hc2
      linarith
    have hρt''_supp : ∀ z, 1 ≤ |z| → deriv (deriv ρt) z = 0 := by
      have hgt1 : ∀ t : ℝ, 1 < |t| → deriv ρt t = 0 := fun t ht => by
        have hev : ρt =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
          exact ρt_eq_zero_of_abs_ge hs.le
        rw [hev.deriv_eq, deriv_const]
      have hgt2 : ∀ t : ℝ, 1 < |t| → deriv (deriv ρt) t = 0 := fun t ht => by
        have hev : deriv ρt =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
          exact hgt1 s hs
        rw [hev.deriv_eq, deriv_const]
      intro z hz
      by_cases hgt : 1 < |z|
      · exact hgt2 z hgt
      · have heq : |z| = 1 := le_antisymm (not_lt.mp hgt) hz
        have hlim : Tendsto (deriv (deriv ρt)) (𝓝 z) (𝓝 (deriv (deriv ρt) z)) := hρt''cd.continuous.continuousAt
        have hseq : ∃ s : ℕ → ℝ, Tendsto s atTop (𝓝 z) ∧ ∀ n, 1 < |s n| := by
          rcases le_or_gt 0 z with hz0 | hz0
          · refine ⟨fun n => z + 1 / ((n : ℝ) + 1), ?_, fun n => ?_⟩
            · simpa [add_zero] using (tendsto_const_nhds (x := z)).add tendsto_one_div_add_atTop_nhds_zero_nat
            · have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              rw [abs_of_pos (by linarith)]; rw [abs_of_nonneg hz0] at heq; linarith
          · refine ⟨fun n => z - 1 / ((n : ℝ) + 1), ?_, fun n => ?_⟩
            · simpa [sub_zero] using (tendsto_const_nhds (x := z)).sub tendsto_one_div_add_atTop_nhds_zero_nat
            · have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
              rw [abs_of_neg (by linarith)]; rw [abs_of_neg hz0] at heq; linarith
        obtain ⟨s, hs, hgt_s⟩ := hseq
        exact tendsto_nhds_unique (hlim.comp hs)
          (tendsto_const_nhds.congr fun n => (hgt2 (s n) (hgt_s n)).symm)
    have hρt''_int : ∫ z : ℝ, deriv (deriv ρt) z = 0 :=
      integral_deriv_eq_zero_of_hasCompactSupport
        (hρt'cd.of_le (WithTop.coe_le_coe.mpr le_top)) ρt_hasCompactSupport.deriv
    have hle := besov_kernel_lintegral_le hρt''cd.continuous hρt''_even hρt''_supp hρt''_int hg
    have hKfin : ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal (z * |deriv (deriv ρt) z|) < ⊤ := by
      obtain ⟨C, _, hC⟩ := exists_bound_of_hasCompactSupport hρt''cd.continuous ρt_hasCompactSupport.deriv.deriv
      calc ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal (z * |deriv (deriv ρt) z|)
          ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal C :=
            setLIntegral_mono' measurableSet_Ioc fun z hz =>
              ENNReal.ofReal_le_ofReal (by nlinarith [hz.1, hz.2, hC z, abs_nonneg (deriv (deriv ρt) z)])
        _ = ENNReal.ofReal C * volume (Ioc (0 : ℝ) 1) := setLIntegral_const (Ioc (0 : ℝ) 1) _
        _ < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top hKfin hB)
  have hvxy_l1 : ∫⁻ p in halfPlane, ‖vxy p‖ₑ < ⊤ := by
    -- Factor vxy (x, y) = 2 * ∫ t, deriv ρ t * scaledConv ψ g 3 (x, y - x * t)
    have hfact : ∀ p ∈ halfPlane,
        vxy p = 2 * ∫ t : ℝ, deriv ρ t * scaledConv ψ g 3 (p.1, p.2 - p.1 * t) := by
      intro p hp
      have hx : 0 < p.1 := hp.1
      change (∫ w : ℝ, deriv ψt ((p.2 - w) / p.1) * g w) / p.1 ^ 3 =
        2 * ∫ t : ℝ, deriv ρ t * ((∫ w : ℝ, ψ ((p.2 - p.1 * t - w) / p.1) * g w) / p.1 ^ 3)
      have hsub : ∀ w : ℝ, deriv ψt ((p.2 - w) / p.1) = 2 * ∫ t : ℝ, deriv ρ t * ψ ((p.2 - p.1 * t - w) / p.1) := by
        intro w
        rw [deriv_ψt_eq_two_conv]
        congr 1
        rw [← integral_sub_left_eq_self' (fun t => deriv ρ ((p.2 - w) / p.1 - t) * ψ t) ((p.2 - w) / p.1)]
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        have h1 : (p.2 - w) / p.1 - ((p.2 - w) / p.1 - t) = t := by ring
        have h2 : (p.2 - w) / p.1 - t = (p.2 - p.1 * t - w) / p.1 := by field_simp [hx.ne']; ring
        rw [h1, h2]
      simp_rw [hsub]
      have hpull : (∫ w : ℝ, (2 * ∫ t : ℝ, deriv ρ t * ψ ((p.2 - p.1 * t - w) / p.1)) * g w) / p.1 ^ 3 =
          2 * ∫ w : ℝ, ∫ t : ℝ, deriv ρ t * (ψ ((p.2 - p.1 * t - w) / p.1) * g w / p.1 ^ 3) := by
        rw [← integral_const_mul, ← integral_div]
        refine integral_congr_ae (Eventually.of_forall fun w => ?_)
        dsimp only; rw [mul_assoc, mul_div_assoc, ← integral_mul_const, ← integral_div]
        congr 1; refine integral_congr_ae (Eventually.of_forall fun t => by ring)
      rw [hpull]
      congr 1
      have hprod : Integrable (fun q : ℝ × ℝ => deriv ρ q.2 * (ψ ((p.2 - p.1 * q.2 - q.1) / p.1) * g q.1 / p.1 ^ 3))
          (volume.prod volume) := by
        have hρ'cd : ContDiff ℝ ∞ (deriv ρ) := contDiff_deriv_infty ρ_contDiff
        have hρ'int : Integrable (deriv ρ) volume :=
          hρ'cd.continuous.integrable_of_hasCompactSupport ρ_hasCompactSupport.deriv
        obtain ⟨Mψ, _, hMψ⟩ := exists_bound_of_hasCompactSupport ψ_contDiff.continuous ψ_hasCompactSupport
        have hm : AEStronglyMeasurable
            (fun q : ℝ × ℝ => deriv ρ q.2 * (ψ ((p.2 - p.1 * q.2 - q.1) / p.1) * g q.1 / p.1 ^ 3))
            (volume.prod volume) := by
          have hrew : (fun q : ℝ × ℝ => deriv ρ q.2 * (ψ ((p.2 - p.1 * q.2 - q.1) / p.1) * g q.1 / p.1 ^ 3)) =
              fun q => (deriv ρ q.2 * ψ ((p.2 - p.1 * q.2 - q.1) / p.1) / p.1 ^ 3) * g q.1 := by ext q; ring
          rw [hrew]
          exact (((hρ'cd.continuous.comp continuous_snd).mul
            (ψ_contDiff.continuous.comp (((continuous_const.sub (continuous_const.mul continuous_snd)).sub
              continuous_fst).div_const p.1))).div_const (p.1 ^ 3)).aestronglyMeasurable.mul
            (hg.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst)
        refine ((hg.norm.mul_prod hρ'int.norm).const_mul (Mψ / p.1 ^ 3)).mono' hm
          (Eventually.of_forall fun q => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_of_pos (pow_pos hx 3)]
        have hle := hMψ ((p.2 - p.1 * q.2 - q.1) / p.1)
        have hnonneg : 0 ≤ |deriv ρ q.2| * |g q.1| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
        rw [Real.norm_eq_abs, Real.norm_eq_abs]
        have hpos : 0 < p.1 ^ 3 := pow_pos hx 3
        calc |deriv ρ q.2| * (|ψ ((p.2 - p.1 * q.2 - q.1) / p.1)| * |g q.1| / p.1 ^ 3)
            ≤ |deriv ρ q.2| * (Mψ * |g q.1| / p.1 ^ 3) := by
              gcongr
          _ = Mψ / p.1 ^ 3 * (|g q.1| * |deriv ρ q.2|) := by ring
      rw [integral_integral_swap hprod]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      dsimp only; rw [integral_const_mul, integral_div]
    have hρ'cd : ContDiff ℝ ∞ (deriv ρ) := contDiff_deriv_infty ρ_contDiff
    have hρ'int : Integrable (deriv ρ) volume :=
      hρ'cd.continuous.integrable_of_hasCompactSupport ρ_hasCompactSupport.deriv
    have hψ_besov : ∫⁻ p in halfPlane, ‖scaledConv ψ g 3 p‖ₑ < ⊤ := by
      have hψ_supp1 : ∀ z : ℝ, 1 ≤ |z| → ψ z = 0 := fun z hz => ψ_eq_zero_of_abs_ge (by linarith)
      have hle := besov_kernel_lintegral_le ψ_contDiff.continuous ψ_even hψ_supp1 integral_ψ hg
      have hKfin : ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal (z * |ψ z|) < ⊤ := by
        obtain ⟨C, _, hC⟩ := exists_bound_of_hasCompactSupport ψ_contDiff.continuous ψ_hasCompactSupport
        calc ∫⁻ z in Ioc (0 : ℝ) 1, ENNReal.ofReal (z * |ψ z|)
            ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal C :=
              setLIntegral_mono' measurableSet_Ioc fun z hz =>
                ENNReal.ofReal_le_ofReal (by nlinarith [hz.1, hz.2, hC z, abs_nonneg (ψ z)])
          _ = ENNReal.ofReal C * volume (Ioc (0 : ℝ) 1) := setLIntegral_const (Ioc (0 : ℝ) 1) _
          _ < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      exact lt_of_le_of_lt hle (ENNReal.mul_lt_top hKfin hB)
    have hbound : ∫⁻ p in halfPlane, ‖vxy p‖ₑ ≤
        2 * (∫⁻ t : ℝ, ‖deriv ρ t‖ₑ) * (∫⁻ p in halfPlane, ‖scaledConv ψ g 3 p‖ₑ) := by
      have hsc_c : ContinuousOn (scaledConv ψ g 3) halfPlane :=
        scaledConv_continuousOn 3 ψ_contDiff ψ_hasCompactSupport hg
      calc ∫⁻ p in halfPlane, ‖vxy p‖ₑ
          = ∫⁻ p in halfPlane, ‖2 * ∫ t : ℝ, deriv ρ t * scaledConv ψ g 3 (p.1, p.2 - p.1 * t)‖ₑ :=
            setLIntegral_congr_fun (measurableSet_Ioi.prod MeasurableSet.univ) fun p hp => by rw [hfact p hp]
        _ ≤ ∫⁻ p in halfPlane, 2 * ∫⁻ t : ℝ, ‖deriv ρ t‖ₑ * ‖scaledConv ψ g 3 (p.1, p.2 - p.1 * t)‖ₑ := by
            refine lintegral_mono fun p => ?_
            rw [enorm_mul]
            have h2e : ‖(2 : ℝ)‖ₑ = 2 := by
              rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_ofNat]
            rw [h2e]
            exact mul_le_mul' le_rfl ((enorm_integral_le_lintegral_enorm _).trans
              (lintegral_mono fun t => by rw [enorm_mul]))
        _ = 2 * ∫⁻ p in halfPlane, ∫⁻ t : ℝ, ‖deriv ρ t‖ₑ * ‖scaledConv ψ g 3 (p.1, p.2 - p.1 * t)‖ₑ :=
            lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top
        _ = 2 * ∫⁻ t : ℝ, ∫⁻ p in halfPlane, ‖deriv ρ t‖ₑ * ‖scaledConv ψ g 3 (p.1, p.2 - p.1 * t)‖ₑ := by
            congr 1
            have hm_all : AEMeasurable (fun r : (ℝ × ℝ) × ℝ =>
                ‖deriv ρ r.2‖ₑ * ‖scaledConv ψ g 3 (r.1.1, r.1.2 - r.1.1 * r.2)‖ₑ)
                ((volume.restrict halfPlane).prod volume) := by
              have h1 : Measurable (fun r : (ℝ × ℝ) × ℝ => ‖deriv ρ r.2‖ₑ) :=
                (hρ'cd.continuous.comp continuous_snd).measurable.enorm
              have hc2 : ContinuousOn (fun r : (ℝ × ℝ) × ℝ => scaledConv ψ g 3 (r.1.1, r.1.2 - r.1.1 * r.2))
                  (halfPlane ×ˢ Set.univ) :=
                hsc_c.comp ((continuous_fst.comp continuous_fst).prodMk
                  ((continuous_snd.comp continuous_fst).sub
                    ((continuous_fst.comp continuous_fst).mul continuous_snd))).continuousOn
                  fun r hr => ⟨hr.1.1, trivial⟩
              have h2 : AEMeasurable (fun r : (ℝ × ℝ) × ℝ => ‖scaledConv ψ g 3 (r.1.1, r.1.2 - r.1.1 * r.2)‖ₑ)
                  ((volume.restrict halfPlane).prod volume) := by
                rw [← Measure.restrict_univ (μ := (volume : Measure ℝ)), Measure.prod_restrict]
                exact (hc2.aestronglyMeasurable ((measurableSet_Ioi.prod MeasurableSet.univ).prod MeasurableSet.univ)).enorm
              exact h1.aemeasurable.mul h2
            exact lintegral_lintegral_swap hm_all
        _ = 2 * ∫⁻ t : ℝ, ‖deriv ρ t‖ₑ * ∫⁻ p in halfPlane, ‖scaledConv ψ g 3 p‖ₑ := by
            congr 1; refine lintegral_congr fun t => ?_
            rw [lintegral_const_mul' _ _ (by simp)]
            congr 1
            rw [halfPlane, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
            have hm1 : AEMeasurable (fun p : ℝ × ℝ => ‖scaledConv ψ g 3 (p.1, p.2 - p.1 * t)‖ₑ)
                ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
              rw [volume_prod_restrict_univ]
              have hc' : ContinuousOn (fun p : ℝ × ℝ => scaledConv ψ g 3 (p.1, p.2 - p.1 * t)) halfPlane :=
                hsc_c.comp (continuous_fst.prodMk (continuous_snd.sub (continuous_fst.mul continuous_const))).continuousOn
                  fun p hp => ⟨hp.1, trivial⟩
              exact (hc'.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).enorm
            have hm2 : AEMeasurable (fun p : ℝ × ℝ => ‖scaledConv ψ g 3 p‖ₑ)
                ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
              rw [volume_prod_restrict_univ]
              exact (hsc_c.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).enorm
            rw [lintegral_prod _ hm1, lintegral_prod _ hm2]
            refine lintegral_congr fun x => ?_
            have hrew : (fun y : ℝ => ‖scaledConv ψ g 3 (x, y - x * t)‖ₑ) =
                fun y => ‖scaledConv ψ g 3 (x, y + (-(x * t)))‖ₑ := by ext y; ring_nf
            rw [hrew]
            exact lintegral_add_right_eq_self (fun y => ‖scaledConv ψ g 3 (x, y)‖ₑ) (-(x * t))
        _ = 2 * (∫⁻ t : ℝ, ‖deriv ρ t‖ₑ) * (∫⁻ p in halfPlane, ‖scaledConv ψ g 3 p‖ₑ) := by
            rw [lintegral_mul_const _ hρ'cd.continuous.measurable.enorm, mul_assoc]
    exact lt_of_le_of_lt hbound
      (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hρ'int.2) hψ_besov)
  -- Integrability of u, u_xx, u_xy, u_yy on halfPlane
  have hu_int : IntegrableOn u halfPlane volume := by
    refine integrableOn_halfPlane_of_lintegral_lt_top hcu ?_
    rw [halfPlane, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hm : AEMeasurable (fun p : ℝ × ℝ => ‖u p‖ₑ) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      rw [volume_prod_restrict_univ]
      exact (hcu.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).enorm
    rw [lintegral_prod _ hm]
    have hinner : ∀ x ∈ Ioi (0 : ℝ), ∫⁻ y : ℝ, ‖u (x, y)‖ₑ ≤
        (Ioc (0 : ℝ) 2).indicator (fun _ => (∫⁻ z : ℝ, ‖ρt z‖ₑ) * (∫⁻ w : ℝ, ‖g w‖ₑ)) x := by
      intro x hx
      by_cases hx2 : x ≤ 2
      · rw [Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) 2 from ⟨hx, hx2⟩)]
        have hη1 : ‖η x‖ₑ ≤ 1 := by
          rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (η_nonneg _), ← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (η_le_one _)
        calc ∫⁻ y : ℝ, ‖η x * v (x, y)‖ₑ
            = ‖η x‖ₑ * ∫⁻ y : ℝ, ‖v (x, y)‖ₑ := by
              simp_rw [enorm_mul]; exact lintegral_const_mul' _ _ (by simp)
          _ ≤ 1 * ((∫⁻ z : ℝ, ‖ρt z‖ₑ) * (∫⁻ w : ℝ, ‖g w‖ₑ)) := by
              have hle := scaledConv_lintegral_y_le 1 le_rfl ρt_contDiff.continuous hg hx
              simp only [Nat.sub_self, pow_zero, ENNReal.ofReal_one, div_one] at hle
              exact mul_le_mul' hη1 hle
          _ = (∫⁻ z : ℝ, ‖ρt z‖ₑ) * (∫⁻ w : ℝ, ‖g w‖ₑ) := one_mul _
      · push Not at hx2
        rw [Set.indicator_of_notMem (fun h => not_le.mpr hx2 h.2)]
        have h0 : η x = 0 := η_eq_zero_of_abs_ge (by rw [abs_of_pos hx]; exact hx2.le)
        simp [u, h0]
    calc ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y : ℝ, ‖u (x, y)‖ₑ
        ≤ ∫⁻ x in Ioi (0 : ℝ), (Ioc (0 : ℝ) 2).indicator (fun _ => (∫⁻ z : ℝ, ‖ρt z‖ₑ) * (∫⁻ w : ℝ, ‖g w‖ₑ)) x :=
          setLIntegral_mono' measurableSet_Ioi hinner
      _ ≤ ∫⁻ x : ℝ, (Ioc (0 : ℝ) 2).indicator (fun _ => (∫⁻ z : ℝ, ‖ρt z‖ₑ) * (∫⁻ w : ℝ, ‖g w‖ₑ)) x :=
          setLIntegral_le_lintegral _ _
      _ = (∫⁻ z : ℝ, ‖ρt z‖ₑ) * (∫⁻ w : ℝ, ‖g w‖ₑ) * volume (Ioc (0 : ℝ) 2) := by
          rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const]
      _ < ⊤ := by
          rw [Real.volume_Ioc]
          exact ENNReal.mul_lt_top (ENNReal.mul_lt_top integrable_ρt.2 hg.2) ENNReal.ofReal_lt_top
  have hηvxx_int : IntegrableOn (fun p => η p.1 * vxx p) halfPlane volume := by
    refine integrableOn_halfPlane_of_lintegral_lt_top
      ((η_contDiff.continuous.comp continuous_fst).continuousOn.mul hcvxx) ?_
    calc ∫⁻ p in halfPlane, ‖η p.1 * vxx p‖ₑ
        ≤ ∫⁻ p in halfPlane, ‖vxx p‖ₑ := by
          refine lintegral_mono fun p => ?_
          rw [enorm_mul]
          have h1 : ‖η p.1‖ₑ ≤ 1 := by
            rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (η_nonneg _), ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (η_le_one _)
          exact (mul_le_mul' h1 le_rfl).trans_eq (one_mul _)
      _ < ⊤ := hvxx_l1
  have hηvxy_int : IntegrableOn (fun p => η p.1 * vxy p) halfPlane volume := by
    refine integrableOn_halfPlane_of_lintegral_lt_top
      ((η_contDiff.continuous.comp continuous_fst).continuousOn.mul hcvxy) ?_
    calc ∫⁻ p in halfPlane, ‖η p.1 * vxy p‖ₑ
        ≤ ∫⁻ p in halfPlane, ‖vxy p‖ₑ := by
          refine lintegral_mono fun p => ?_
          rw [enorm_mul]
          have h1 : ‖η p.1‖ₑ ≤ 1 := by
            rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (η_nonneg _), ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (η_le_one _)
          exact (mul_le_mul' h1 le_rfl).trans_eq (one_mul _)
      _ < ⊤ := hvxy_l1
  have huyy_int : IntegrableOn u_yy halfPlane volume := by
    refine integrableOn_halfPlane_of_lintegral_lt_top hcuyy ?_
    calc ∫⁻ p in halfPlane, ‖u_yy p‖ₑ
        ≤ ∫⁻ p in halfPlane, ‖vyy p‖ₑ := by
          refine lintegral_mono fun p => ?_
          rw [enorm_mul]
          have h1 : ‖η p.1‖ₑ ≤ 1 := by
            rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (η_nonneg _), ← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal (η_le_one _)
          exact (mul_le_mul' h1 le_rfl).trans_eq (one_mul _)
      _ < ⊤ := hvyy_l1
  -- Cutoff-derivative terms are supported on [1, 2] × ℝ, hence in L^1(Ω)
  have hcut_v : IntegrableOn (fun p => deriv (deriv η) p.1 * v p) halfPlane volume :=
    integrableOn_halfPlane_of_lintegral_lt_top
      ((hη''cd.continuous.comp continuous_fst).continuousOn.mul hcv)
      (lintegral_scaledConv_Icc_lt_top 1 le_rfl ρt_contDiff ρt_hasCompactSupport hg hη''cd.continuous hη''_supp)
  have hcut_vx : IntegrableOn (fun p => 2 * deriv η p.1 * vx p) halfPlane volume :=
    integrableOn_halfPlane_of_lintegral_lt_top
      (((continuous_const.mul (hη'cd.continuous.comp continuous_fst)).continuousOn).mul hcvx)
      (by
        change ∫⁻ p in halfPlane, ‖(fun x => 2 * deriv η x) p.1 * scaledConv ψt g 2 p‖ₑ < ⊤
        exact lintegral_scaledConv_Icc_lt_top 2 (by norm_num) ψt_contDiff ψt_hasCompactSupport hg
          (continuous_const.mul hη'cd.continuous) fun x hx hnot => by simp [hη'_supp x hx hnot])
  have hcut_vy : IntegrableOn (fun p => deriv η p.1 * vy p) halfPlane volume :=
    integrableOn_halfPlane_of_lintegral_lt_top
      ((hη'cd.continuous.comp continuous_fst).continuousOn.mul hcvy)
      (lintegral_scaledConv_Icc_lt_top 2 (by norm_num) hρt'cd ρt_hasCompactSupport.deriv hg hη'cd.continuous hη'_supp)
  have huxx_int : IntegrableOn u_xx halfPlane volume := (hcut_v.add hcut_vx).add hηvxx_int
  have huxy_int : IntegrableOn u_xy halfPlane volume := hcut_vy.add hηvxy_int
  -- u_x and u_y vanish for x ≥ 2, so by 1D FTC on [x, 2] they belong to L^1(Ω)
  have hux_zero_ge2 : ∀ {x : ℝ}, 2 ≤ x → ∀ y : ℝ, u_x (x, y) = 0 := by
    intro x hx y
    have hη0 : η x = 0 := η_eq_zero_of_abs_ge (by rw [abs_of_pos (by linarith)]; exact hx)
    have hη'0 : deriv η x = 0 := by
      by_cases hgt : 2 < x
      · exact hη'_supp x (by linarith) (fun h => not_lt.mpr h.2 hgt)
      · have heq : x = 2 := le_antisymm (not_lt.mp hgt) hx
        have hlim : Tendsto (deriv η) (𝓝 2) (𝓝 (deriv η 2)) := hη'cd.continuous.continuousAt
        have hseq : Tendsto (fun n : ℕ => (2 : ℝ) + 1 / ((n : ℝ) + 1)) atTop (𝓝 2) := by
          simpa [add_zero] using (tendsto_const_nhds (x := (2 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
        have h0 : Tendsto (fun n : ℕ => deriv η (2 + 1 / ((n : ℝ) + 1))) atTop (𝓝 0) :=
          tendsto_const_nhds.congr fun n => by
            have hp : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            exact (hη'_supp _ (by linarith) (fun h => by linarith [h.2])).symm
        rw [heq]; exact tendsto_nhds_unique (hlim.comp hseq) h0
    simp [u_x, hη0, hη'0]
  have huy_zero_ge2 : ∀ {x : ℝ}, 2 ≤ x → ∀ y : ℝ, u_y (x, y) = 0 := fun {x} hx y => by
    have hη0 : η x = 0 := η_eq_zero_of_abs_ge (by rw [abs_of_pos (by linarith)]; exact hx)
    simp [u_y, hη0]
  have hux_ftc : ∀ {x : ℝ}, 0 < x → x ≤ 2 → ∀ y : ℝ, u_x (x, y) = -(∫ t in x..2, u_xx (t, y)) := by
    intro x hx hx2 y
    have hd : ∀ t ∈ uIcc x 2, HasDerivAt (fun s => u_x (s, y)) (u_xx (t, y)) t := by
      intro t ht
      rw [Set.uIcc_of_le hx2] at ht
      exact hux_dx (lt_of_lt_of_le hx ht.1) y
    have hc : ContinuousOn (fun t => u_xx (t, y)) (uIcc x 2) := by
      rw [Set.uIcc_of_le hx2]
      exact hcuxx.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨lt_of_lt_of_le hx ht.1, trivial⟩
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    rw [hux_zero_ge2 le_rfl y, zero_sub] at h
    linarith
  have huy_ftc : ∀ {x : ℝ}, 0 < x → x ≤ 2 → ∀ y : ℝ, u_y (x, y) = -(∫ t in x..2, u_xy (t, y)) := by
    intro x hx hx2 y
    have hd : ∀ t ∈ uIcc x 2, HasDerivAt (fun s => u_y (s, y)) (u_xy (t, y)) t := by
      intro t ht
      rw [Set.uIcc_of_le hx2] at ht
      exact huy_dx (lt_of_lt_of_le hx ht.1) y
    have hc : ContinuousOn (fun t => u_xy (t, y)) (uIcc x 2) := by
      rw [Set.uIcc_of_le hx2]
      exact hcuxy.comp (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨lt_of_lt_of_le hx ht.1, trivial⟩
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
    rw [huy_zero_ge2 le_rfl y, zero_sub] at h
    linarith
  have hux_int : IntegrableOn u_x halfPlane volume := by
    refine integrableOn_halfPlane_of_lintegral_lt_top hcux ?_
    rw [halfPlane, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hm : AEMeasurable (fun p : ℝ × ℝ => ‖u_x p‖ₑ) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      rw [volume_prod_restrict_univ]
      exact (hcux.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).enorm
    rw [lintegral_prod _ hm]
    have hinner : ∀ x ∈ Ioi (0 : ℝ), ∫⁻ y : ℝ, ‖u_x (x, y)‖ₑ ≤
        (Ioc (0 : ℝ) 2).indicator (fun _ => ∫⁻ p in halfPlane, ‖u_xx p‖ₑ) x := by
      intro x hx
      by_cases hx2 : x ≤ 2
      · rw [Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) 2 from ⟨hx, hx2⟩)]
        have hle_y : ∀ y : ℝ, ‖u_x (x, y)‖ₑ ≤ ∫⁻ t in Ioi (0 : ℝ), ‖u_xx (t, y)‖ₑ := fun y => by
          rw [hux_ftc hx hx2 y, enorm_neg, intervalIntegral.integral_of_le hx2]
          exact (enorm_integral_le_lintegral_enorm _).trans
            (lintegral_mono_set fun t ht => lt_of_lt_of_le hx ht.1.le)
        calc ∫⁻ y : ℝ, ‖u_x (x, y)‖ₑ
            ≤ ∫⁻ y : ℝ, ∫⁻ t in Ioi (0 : ℝ), ‖u_xx (t, y)‖ₑ := lintegral_mono hle_y
          _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ, ‖u_xx (t, y)‖ₑ := by
              have hm2 : AEMeasurable (fun p : ℝ × ℝ => ‖u_xx p‖ₑ) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
                rw [volume_prod_restrict_univ]
                exact (hcuxx.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).enorm
              exact (lintegral_lintegral_swap hm2).symm
          _ = ∫⁻ p in halfPlane, ‖u_xx p‖ₑ := by
              have hm2 : AEMeasurable (fun p : ℝ × ℝ => ‖u_xx p‖ₑ) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
                rw [volume_prod_restrict_univ]
                exact (hcuxx.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).enorm
              rw [halfPlane, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hm2]
      · push Not at hx2
        rw [Set.indicator_of_notMem (fun h => not_le.mpr hx2 h.2)]
        simp [hux_zero_ge2 hx2.le]
    calc ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y : ℝ, ‖u_x (x, y)‖ₑ
        ≤ ∫⁻ x in Ioi (0 : ℝ), (Ioc (0 : ℝ) 2).indicator (fun _ => ∫⁻ p in halfPlane, ‖u_xx p‖ₑ) x :=
          setLIntegral_mono' measurableSet_Ioi hinner
      _ ≤ ∫⁻ x : ℝ, (Ioc (0 : ℝ) 2).indicator (fun _ => ∫⁻ p in halfPlane, ‖u_xx p‖ₑ) x :=
          setLIntegral_le_lintegral _ _
      _ = (∫⁻ p in halfPlane, ‖u_xx p‖ₑ) * volume (Ioc (0 : ℝ) 2) := by
          rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const]
      _ < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.mul_lt_top huxx_int.2 ENNReal.ofReal_lt_top
  have huy_int : IntegrableOn u_y halfPlane volume := by
    refine integrableOn_halfPlane_of_lintegral_lt_top hcuy ?_
    rw [halfPlane, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
    have hm : AEMeasurable (fun p : ℝ × ℝ => ‖u_y p‖ₑ) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
      rw [volume_prod_restrict_univ]
      exact (hcuy.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).enorm
    rw [lintegral_prod _ hm]
    have hinner : ∀ x ∈ Ioi (0 : ℝ), ∫⁻ y : ℝ, ‖u_y (x, y)‖ₑ ≤
        (Ioc (0 : ℝ) 2).indicator (fun _ => ∫⁻ p in halfPlane, ‖u_xy p‖ₑ) x := by
      intro x hx
      by_cases hx2 : x ≤ 2
      · rw [Set.indicator_of_mem (show x ∈ Ioc (0 : ℝ) 2 from ⟨hx, hx2⟩)]
        have hle_y : ∀ y : ℝ, ‖u_y (x, y)‖ₑ ≤ ∫⁻ t in Ioi (0 : ℝ), ‖u_xy (t, y)‖ₑ := fun y => by
          rw [huy_ftc hx hx2 y, enorm_neg, intervalIntegral.integral_of_le hx2]
          exact (enorm_integral_le_lintegral_enorm _).trans
            (lintegral_mono_set fun t ht => lt_of_lt_of_le hx ht.1.le)
        calc ∫⁻ y : ℝ, ‖u_y (x, y)‖ₑ
            ≤ ∫⁻ y : ℝ, ∫⁻ t in Ioi (0 : ℝ), ‖u_xy (t, y)‖ₑ := lintegral_mono hle_y
          _ = ∫⁻ t in Ioi (0 : ℝ), ∫⁻ y : ℝ, ‖u_xy (t, y)‖ₑ := by
              have hm2 : AEMeasurable (fun p : ℝ × ℝ => ‖u_xy p‖ₑ) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
                rw [volume_prod_restrict_univ]
                exact (hcuxy.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).enorm
              exact (lintegral_lintegral_swap hm2).symm
          _ = ∫⁻ p in halfPlane, ‖u_xy p‖ₑ := by
              have hm2 : AEMeasurable (fun p : ℝ × ℝ => ‖u_xy p‖ₑ) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
                rw [volume_prod_restrict_univ]
                exact (hcuxy.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).enorm
              rw [halfPlane, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod _ hm2]
      · push Not at hx2
        rw [Set.indicator_of_notMem (fun h => not_le.mpr hx2 h.2)]
        simp [huy_zero_ge2 hx2.le]
    calc ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y : ℝ, ‖u_y (x, y)‖ₑ
        ≤ ∫⁻ x in Ioi (0 : ℝ), (Ioc (0 : ℝ) 2).indicator (fun _ => ∫⁻ p in halfPlane, ‖u_xy p‖ₑ) x :=
          setLIntegral_mono' measurableSet_Ioi hinner
      _ ≤ ∫⁻ x : ℝ, (Ioc (0 : ℝ) 2).indicator (fun _ => ∫⁻ p in halfPlane, ‖u_xy p‖ₑ) x :=
          setLIntegral_le_lintegral _ _
      _ = (∫⁻ p in halfPlane, ‖u_xy p‖ₑ) * volume (Ioc (0 : ℝ) 2) := by
          rw [lintegral_indicator measurableSet_Ioc, setLIntegral_const]
      _ < ⊤ := by rw [Real.volume_Ioc]; exact ENNReal.mul_lt_top huxy_int.2 ENNReal.ofReal_lt_top
  -- Helper: bounding a compactly supported continuous function on ℝ × ℝ
  have hex_bound2 : ∀ {F : ℝ × ℝ → ℝ}, Continuous F → HasCompactSupport F → ∃ C : ℝ, 0 ≤ C ∧ ∀ p, |F p| ≤ C := by
    intro F hFc hFs
    obtain ⟨C, hC⟩ := hFs.isCompact.exists_bound_of_continuousOn hFc.continuousOn
    refine ⟨max C 0, le_max_right _ _, fun p => ?_⟩
    by_cases hp : p ∈ tsupport F
    · exact (show |F p| ≤ C by simpa [Real.norm_eq_abs] using hC p hp).trans (le_max_left _ _)
    · rw [image_eq_zero_of_notMem_tsupport hp, abs_zero]; exact le_max_right _ _
  -- Helper: partialX and partialY of smooth compactly supported Φ are continuous and compactly supported
  have hΦ_px_cd : ∀ {Φ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      Continuous (partialX Φ) ∧ HasCompactSupport (partialX Φ) := by
    intro Φ hΦcd hΦsupp
    have hpx_eq : partialX Φ = fun p => fderiv ℝ Φ p (1, 0) := by
      ext p; unfold partialX
      have hd : HasDerivAt (fun x => Φ (x, p.2)) (fderiv ℝ Φ p (1, 0)) p.1 := by
        have h1 : HasFDerivAt Φ (fderiv ℝ Φ p) p := (hΦcd.differentiable (by simp)).differentiableAt.hasFDerivAt
        have h2 : HasDerivAt (fun x : ℝ => (x, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
          (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
        exact h1.comp_hasDerivAt p.1 h2
      exact hd.deriv
    have hcont : Continuous (partialX Φ) := by
      rw [hpx_eq]
      exact ((hΦcd.continuous_fderiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const)
    have hsupp : HasCompactSupport (partialX Φ) := by
      refine HasCompactSupport.of_support_subset_isCompact hΦsupp.isCompact ?_
      intro p hp
      by_contra hnot
      apply hp
      have hopen : IsOpen (tsupport Φ)ᶜ := (isClosed_tsupport Φ).isOpen_compl
      have hev : (fun x => Φ (x, p.2)) =ᶠ[𝓝 p.1] fun _ => (0 : ℝ) := by
        have hmem : (p.1, p.2) ∈ (tsupport Φ)ᶜ := hnot
        have hcont_slice : Continuous (fun x : ℝ => (x, p.2)) := continuous_id.prodMk continuous_const
        filter_upwards [(hopen.preimage hcont_slice).mem_nhds hmem] with x hx
        exact image_eq_zero_of_notMem_tsupport hx
      unfold partialX; rw [hev.deriv_eq, deriv_const]
    exact ⟨hcont, hsupp⟩
  have hΦ_py_cd : ∀ {Φ : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      Continuous (partialY Φ) ∧ HasCompactSupport (partialY Φ) := by
    intro Φ hΦcd hΦsupp
    have hpy_eq : partialY Φ = fun p => fderiv ℝ Φ p (0, 1) := by
      ext p; unfold partialY
      have hd : HasDerivAt (fun y => Φ (p.1, y)) (fderiv ℝ Φ p (0, 1)) p.2 := by
        have h1 : HasFDerivAt Φ (fderiv ℝ Φ p) p := (hΦcd.differentiable (by simp)).differentiableAt.hasFDerivAt
        have h2 : HasDerivAt (fun y : ℝ => (p.1, y)) ((0 : ℝ), (1 : ℝ)) p.2 :=
          (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
        exact h1.comp_hasDerivAt p.2 h2
      exact hd.deriv
    have hcont : Continuous (partialY Φ) := by
      rw [hpy_eq]
      exact ((hΦcd.continuous_fderiv (by simp : (∞ : WithTop ℕ∞) ≠ 0)).clm_apply continuous_const)
    have hsupp : HasCompactSupport (partialY Φ) := by
      refine HasCompactSupport.of_support_subset_isCompact hΦsupp.isCompact ?_
      intro p hp
      by_contra hnot
      apply hp
      have hopen : IsOpen (tsupport Φ)ᶜ := (isClosed_tsupport Φ).isOpen_compl
      have hev : (fun y => Φ (p.1, y)) =ᶠ[𝓝 p.2] fun _ => (0 : ℝ) := by
        have hmem : (p.1, p.2) ∈ (tsupport Φ)ᶜ := hnot
        have hcont_slice : Continuous (fun y : ℝ => (p.1, y)) := continuous_const.prodMk continuous_id
        filter_upwards [(hopen.preimage hcont_slice).mem_nhds hmem] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      unfold partialY; rw [hev.deriv_eq, deriv_const]
    exact ⟨hcont, hsupp⟩
  -- General y-IBP on halfPlane
  have hibp_y : ∀ {F Fy : ℝ × ℝ → ℝ}, ContinuousOn F halfPlane → ContinuousOn Fy halfPlane →
      IntegrableOn F halfPlane volume → IntegrableOn Fy halfPlane volume →
      (∀ {x : ℝ}, 0 < x → ∀ y : ℝ, HasDerivAt (fun t => F (x, t)) (Fy (x, y)) y) →
      ∀ Φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
        ∫ p in halfPlane, F p * partialY Φ p = -(∫ p in halfPlane, Fy p * Φ p) := by
    intro F Fy hFc hFyc hFi hFyi hFd Φ hΦcd hΦsupp
    obtain ⟨hpy_c, hpy_s⟩ := hΦ_py_cd hΦcd hΦsupp
    obtain ⟨MΦ, _, hMΦ⟩ := hex_bound2 hΦcd.continuous hΦsupp
    obtain ⟨Mpy, _, hMpy⟩ := hex_bound2 hpy_c hpy_s
    have hint1 : IntegrableOn (fun p => F p * partialY Φ p) halfPlane volume :=
      (hFi.norm.const_mul Mpy).mono'
        ((hFc.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).mul hpy_c.aestronglyMeasurable)
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMpy p) (abs_nonneg _) |>.trans_eq (mul_comm _ _))
    have hint2 : IntegrableOn (fun p => Fy p * Φ p) halfPlane volume :=
      (hFyi.norm.const_mul MΦ).mono'
        ((hFyc.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).mul hΦcd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMΦ p) (abs_nonneg _) |>.trans_eq (mul_comm _ _))
    have hsum0 : ∫ p in halfPlane, (F p * partialY Φ p + Fy p * Φ p) = 0 := by
      rw [halfPlane, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
      have hint_sum : Integrable (fun p : ℝ × ℝ => F p * partialY Φ p + Fy p * Φ p)
          ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
        rw [volume_prod_restrict_univ]; exact hint1.add hint2
      rw [integral_prod _ hint_sum]
      have hslice : ∀ x ∈ Ioi (0 : ℝ), ∫ y : ℝ, (F (x, y) * partialY Φ (x, y) + Fy (x, y) * Φ (x, y)) = 0 := by
        intro x hx
        have hderiv : ∀ y : ℝ, HasDerivAt (fun t => F (x, t) * Φ (x, t))
            (Fy (x, y) * Φ (x, y) + F (x, y) * partialY Φ (x, y)) y := fun y => by
          have hΦy : HasDerivAt (fun t => Φ (x, t)) (partialY Φ (x, y)) y := by
            have h1 : DifferentiableAt ℝ (fun t => Φ (x, t)) y :=
              ((hΦcd.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)).differentiableAt
            exact h1.hasDerivAt
          exact (hFd hx y).mul hΦy
        have hcd1 : ContDiff ℝ 1 (fun t => F (x, t) * Φ (x, t)) := by
          rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiff_succ_iff_deriv]
          refine ⟨fun y => (hderiv y).differentiableAt, fun h => by simp at h, ?_⟩
          have hdeq : deriv (fun t => F (x, t) * Φ (x, t)) =
              fun y => Fy (x, y) * Φ (x, y) + F (x, y) * partialY Φ (x, y) := by
            ext y; exact (hderiv y).deriv
          rw [hdeq, contDiff_zero]
          exact ((hFyc.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hx, trivial⟩).mul
            (hΦcd.continuous.comp (continuous_const.prodMk continuous_id))).add
            ((hFc.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hx, trivial⟩).mul
              (hpy_c.comp (continuous_const.prodMk continuous_id)))
        have hsupp_slice : HasCompactSupport (fun t => F (x, t) * Φ (x, t)) := by
          obtain ⟨R, hR⟩ := hΦsupp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
          refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
          intro y hy; by_contra hnot; apply hy
          have hnot_mem : (x, y) ∉ tsupport Φ := fun h => by
            have hle := hR h
            rw [Metric.mem_closedBall, dist_zero_right] at hle
            have hy_le : |y| ≤ R := (show |y| ≤ ‖(x, y)‖ by simp [← Real.norm_eq_abs]).trans hle
            exact hnot (abs_le.mp hy_le)
          dsimp only; rw [image_eq_zero_of_notMem_tsupport hnot_mem, mul_zero]
        have h0 := integral_deriv_eq_zero_of_hasCompactSupport hcd1 hsupp_slice
        have heq : (fun y : ℝ => F (x, y) * partialY Φ (x, y) + Fy (x, y) * Φ (x, y)) =
            deriv (fun t => F (x, t) * Φ (x, t)) := by
          ext y; rw [(hderiv y).deriv]; ring
        rw [heq, h0]
      rw [setIntegral_congr_fun measurableSet_Ioi hslice]; simp
    rw [integral_add hint1 hint2] at hsum0
    linarith
  -- General x-IBP on (ε, ∞) × ℝ for any ε > 0
  have hibp_x_eps : ∀ {F Fx : ℝ × ℝ → ℝ}, ContinuousOn F halfPlane → ContinuousOn Fx halfPlane →
      IntegrableOn F halfPlane volume → IntegrableOn Fx halfPlane volume →
      (∀ {x : ℝ}, 0 < x → ∀ y : ℝ, HasDerivAt (fun t => F (t, y)) (Fx (x, y)) x) →
      ∀ Φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      ∀ {ε : ℝ}, 0 < ε →
        ∫ p in Ioi ε ×ˢ Set.univ, (F p * partialX Φ p + Fx p * Φ p) = -(∫ y : ℝ, F (ε, y) * Φ (ε, y)) := by
    intro F Fx hFc hFxc hFi hFxi hFd Φ hΦcd hΦsupp ε hε
    obtain ⟨hpx_c, hpx_s⟩ := hΦ_px_cd hΦcd hΦsupp
    obtain ⟨MΦ, _, hMΦ⟩ := hex_bound2 hΦcd.continuous hΦsupp
    obtain ⟨Mpx, _, hMpx⟩ := hex_bound2 hpx_c hpx_s
    obtain ⟨R0, hR0⟩ := hΦsupp.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
    set R := max R0 ε + 1
    have hεR : ε < R := by linarith [le_max_right R0 ε]
    have hΦ_geR : ∀ x ≥ R, ∀ y, Φ (x, y) = 0 := fun x hx y => by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hle := hR0 hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hle
      have hx_le : |x| ≤ R0 := (show |x| ≤ ‖(x, y)‖ by simp [← Real.norm_eq_abs]).trans hle
      linarith [le_abs_self x, le_max_left R0 ε]
    have hpx_geR : ∀ x ≥ R, ∀ y, partialX Φ (x, y) = 0 := fun x hx y => by
      have hev : (fun t => Φ (t, y)) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [isOpen_Ioi.mem_nhds (show max R0 ε + 1 / 2 < x by linarith)] with t ht
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have hle := hR0 hmem
        rw [Metric.mem_closedBall, dist_zero_right] at hle
        have ht_le : |t| ≤ R0 := (show |t| ≤ ‖(t, y)‖ by simp [← Real.norm_eq_abs]).trans hle
        linarith [le_abs_self t, le_max_left R0 ε, ht.out]
      unfold partialX; rw [hev.deriv_eq, deriv_const]
    have hsub_hp : Ioi ε ×ˢ Set.univ ⊆ halfPlane :=
      Set.prod_mono (fun x (hx : ε < x) => show 0 < x by linarith) Set.Subset.rfl
    have hint1 : IntegrableOn (fun p => F p * partialX Φ p) (Ioi ε ×ˢ Set.univ) volume :=
      ((hFi.mono_set hsub_hp).norm.const_mul Mpx).mono'
        (((hFc.mono hsub_hp).aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).mul hpx_c.aestronglyMeasurable)
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMpx p) (abs_nonneg _) |>.trans_eq (mul_comm _ _))
    have hint2 : IntegrableOn (fun p => Fx p * Φ p) (Ioi ε ×ˢ Set.univ) volume :=
      ((hFxi.mono_set hsub_hp).norm.const_mul MΦ).mono'
        (((hFxc.mono hsub_hp).aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).mul hΦcd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMΦ p) (abs_nonneg _) |>.trans_eq (mul_comm _ _))
    have hint_sum : Integrable (fun p : ℝ × ℝ => F p * partialX Φ p + Fx p * Φ p)
        ((volume.restrict (Ioi ε)).prod volume) := by
      rw [volume_prod_restrict_univ]; exact hint1.add hint2
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm _ hint_sum]
    rw [← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    have hvanish : ∫ x in Ioi ε, (F (x, y) * partialX Φ (x, y) + Fx (x, y) * Φ (x, y)) =
        ∫ x in Ioc ε R, (F (x, y) * partialX Φ (x, y) + Fx (x, y) * Φ (x, y)) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      congr 1; ext x
      by_cases hx : x ∈ Ioc ε R
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (show x ∈ Ioi ε from hx.1)]
      · rw [Set.indicator_of_notMem hx]
        by_cases hxε : ε < x
        · rw [Set.indicator_of_mem (show x ∈ Ioi ε from hxε)]
          have hxR : R ≤ x := by
            simp only [Set.mem_Ioc, not_and_or, not_le, not_lt] at hx
            rcases hx with h | h
            · linarith
            · exact h.le
          rw [hpx_geR x hxR y, hΦ_geR x hxR y]; ring
        · rw [Set.indicator_of_notMem (show x ∉ Ioi ε from hxε)]
    dsimp only; rw [hvanish, ← intervalIntegral.integral_of_le hεR.le]
    have hderiv : ∀ x ∈ uIcc ε R, HasDerivAt (fun t => F (t, y) * Φ (t, y))
        (Fx (x, y) * Φ (x, y) + F (x, y) * partialX Φ (x, y)) x := by
      intro x hx
      rw [Set.uIcc_of_le hεR.le] at hx
      have hΦx : HasDerivAt (fun t => Φ (t, y)) (partialX Φ (x, y)) x :=
        (((hΦcd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)).differentiableAt).hasDerivAt
      exact (hFd (lt_of_lt_of_le hε hx.1) y).mul hΦx
    have hc_int : ContinuousOn (fun x => Fx (x, y) * Φ (x, y) + F (x, y) * partialX Φ (x, y)) (uIcc ε R) := by
      rw [Set.uIcc_of_le hεR.le]
      exact ((hFxc.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨lt_of_lt_of_le hε hx.1, trivial⟩).mul
        (hΦcd.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn).add
        ((hFc.comp (continuousOn_id.prodMk continuousOn_const) fun x hx => ⟨lt_of_lt_of_le hε hx.1, trivial⟩).mul
          (hpx_c.comp (continuous_id.prodMk continuous_const)).continuousOn)
    have hcomm : (fun x => F (x, y) * partialX Φ (x, y) + Fx (x, y) * Φ (x, y)) =
        fun x => Fx (x, y) * Φ (x, y) + F (x, y) * partialX Φ (x, y) := by ext x; ring
    rw [hcomm, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hc_int.intervalIntegrable,
        hΦ_geR R le_rfl y, mul_zero, zero_sub]
  -- Interior x-IBP when tsupport Φ ⊆ halfPlane
  have hibp_x_int : ∀ {F Fx : ℝ × ℝ → ℝ}, ContinuousOn F halfPlane → ContinuousOn Fx halfPlane →
      IntegrableOn F halfPlane volume → IntegrableOn Fx halfPlane volume →
      (∀ {x : ℝ}, 0 < x → ∀ y : ℝ, HasDerivAt (fun t => F (t, y)) (Fx (x, y)) x) →
      ∀ Φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ → tsupport Φ ⊆ halfPlane →
        ∫ p in halfPlane, F p * partialX Φ p = -(∫ p in halfPlane, Fx p * Φ p) := by
    intro F Fx hFc hFxc hFi hFxi hFd Φ hΦcd hΦsupp hΦsub
    obtain ⟨hpx_c, hpx_s⟩ := hΦ_px_cd hΦcd hΦsupp
    obtain ⟨MΦ, _, hMΦ⟩ := hex_bound2 hΦcd.continuous hΦsupp
    obtain ⟨Mpx, _, hMpx⟩ := hex_bound2 hpx_c hpx_s
    -- Since tsupport Φ is compact and ⊆ (0, ∞) × ℝ, there is ε > 0 with x > ε on tsupport Φ
    have hε_ex : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ tsupport Φ, ε < p.1 := by
      by_cases hne : (tsupport Φ).Nonempty
      · obtain ⟨p0, hp0, hmin⟩ := hΦsupp.isCompact.exists_isMinOn hne continuous_fst.continuousOn
        have hp0_pos : 0 < p0.1 := (hΦsub hp0).1
        exact ⟨p0.1 / 2, half_pos hp0_pos, fun p hp => by have hle : p0.1 ≤ p.1 := hmin hp; linarith⟩
      · exact ⟨1, one_pos, fun p hp => absurd ⟨p, hp⟩ hne⟩
    obtain ⟨ε, hε, hε_min⟩ := hε_ex
    have hΦ_leε : ∀ p : ℝ × ℝ, p.1 ≤ ε → Φ p = 0 := fun p hp =>
      image_eq_zero_of_notMem_tsupport fun hmem => not_lt.mpr hp (hε_min p hmem)
    have hpx_leε : ∀ p : ℝ × ℝ, p.1 ≤ ε → partialX Φ p = 0 := fun p hp => by
      by_contra hne
      have hmem : p ∈ tsupport (partialX Φ) := subset_tsupport _ hne
      -- tsupport (partialX Φ) ⊆ tsupport Φ
      have hsub_supp : tsupport (partialX Φ) ⊆ tsupport Φ := by
        refine closure_minimal ?_ (isClosed_tsupport Φ)
        intro q hq; by_contra hnot; apply hq
        have hopen : IsOpen (tsupport Φ)ᶜ := (isClosed_tsupport Φ).isOpen_compl
        have hev : (fun x => Φ (x, q.2)) =ᶠ[𝓝 q.1] fun _ => (0 : ℝ) := by
          filter_upwards [(hopen.preimage (continuous_id.prodMk continuous_const)).mem_nhds hnot] with x hx
          exact image_eq_zero_of_notMem_tsupport hx
        unfold partialX; rw [hev.deriv_eq, deriv_const]
      exact not_lt.mpr hp (hε_min p (hsub_supp hmem))
    have hε_eq := hibp_x_eps hFc hFxc hFi hFxi hFd Φ hΦcd hΦsupp hε
    have hbdy0 : ∫ y : ℝ, F (ε, y) * Φ (ε, y) = 0 := by
      have h0 : ∀ y : ℝ, F (ε, y) * Φ (ε, y) = 0 := fun y => by rw [hΦ_leε (ε, y) le_rfl, mul_zero]
      simp [h0]
    rw [hbdy0, neg_zero] at hε_eq
    have hdom_eq : ∫ p in halfPlane, (F p * partialX Φ p + Fx p * Φ p) =
        ∫ p in Ioi ε ×ˢ Set.univ, (F p * partialX Φ p + Fx p * Φ p) := by
      rw [halfPlane, ← integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ),
          ← integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ)]
      congr 1; ext p
      by_cases hp : p ∈ Ioi ε ×ˢ Set.univ
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem (show p ∈ Ioi (0 : ℝ) ×ˢ Set.univ from ⟨hε.trans hp.1, trivial⟩)]
      · rw [Set.indicator_of_notMem hp]
        by_cases hp0 : p ∈ Ioi (0 : ℝ) ×ˢ Set.univ
        · rw [Set.indicator_of_mem hp0]
          have hle : p.1 ≤ ε := by
            by_contra hgt; push Not at hgt; exact hp ⟨hgt, trivial⟩
          rw [hpx_leε p hle, hΦ_leε p hle]; ring
        · rw [Set.indicator_of_notMem hp0]
    have hint1 : IntegrableOn (fun p => F p * partialX Φ p) halfPlane volume :=
      (hFi.norm.const_mul Mpx).mono'
        ((hFc.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).mul hpx_c.aestronglyMeasurable)
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMpx p) (abs_nonneg _) |>.trans_eq (mul_comm _ _))
    have hint2 : IntegrableOn (fun p => Fx p * Φ p) halfPlane volume :=
      (hFxi.norm.const_mul MΦ).mono'
        ((hFxc.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).mul hΦcd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMΦ p) (abs_nonneg _) |>.trans_eq (mul_comm _ _))
    rw [← hdom_eq, integral_add hint1 hint2] at hε_eq
    linarith
  -- Trace identity for u: let ε_n = 1 / (n + 2) → 0⁺ in hibp_x_eps
  have htrace_u : ∀ Φ : ℝ × ℝ → ℝ, ContDiff ℝ ∞ Φ → HasCompactSupport Φ →
      ∫ p in halfPlane, u p * partialX Φ p =
        -(∫ p in halfPlane, u_x p * Φ p) - ∫ y : ℝ, g y * Φ (0, y) := by
    intro Φ hΦcd hΦsupp
    obtain ⟨hpx_c, hpx_s⟩ := hΦ_px_cd hΦcd hΦsupp
    obtain ⟨MΦ, hMΦ0, hMΦ⟩ := hex_bound2 hΦcd.continuous hΦsupp
    obtain ⟨Mpx, hMpx0, hMpx⟩ := hex_bound2 hpx_c hpx_s
    let εs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
    have hε_pos : ∀ n : ℕ, 0 < εs n := fun n => by positivity
    have hε_lt1 : ∀ n : ℕ, εs n < 1 := fun n => by
      dsimp only [εs]; rw [div_lt_one (by positivity)]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hε_lim : Tendsto εs atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => hε_pos n⟩
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h.congr fun n => ?_
      dsimp only [Function.comp_def, εs]; push_cast; ring_nf
    have hint1 : IntegrableOn (fun p => u p * partialX Φ p) halfPlane volume :=
      (hu_int.norm.const_mul Mpx).mono'
        ((hcu.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).mul hpx_c.aestronglyMeasurable)
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMpx p) (abs_nonneg _) |>.trans_eq (mul_comm _ _))
    have hint2 : IntegrableOn (fun p => u_x p * Φ p) halfPlane volume :=
      (hux_int.norm.const_mul MΦ).mono'
        ((hcux.aestronglyMeasurable (measurableSet_Ioi.prod MeasurableSet.univ)).mul hΦcd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMΦ p) (abs_nonneg _) |>.trans_eq (mul_comm _ _))
    have hlhs_lim : Tendsto (fun n : ℕ => ∫ p in Ioi (εs n) ×ˢ Set.univ, (u p * partialX Φ p + u_x p * Φ p))
        atTop (𝓝 (∫ p in halfPlane, (u p * partialX Φ p + u_x p * Φ p))) := by
      have hrew : ∀ n : ℕ, (∫ p in Ioi (εs n) ×ˢ Set.univ, (u p * partialX Φ p + u_x p * Φ p)) =
          ∫ p in halfPlane, (Ioi (εs n) ×ˢ Set.univ).indicator (fun p => u p * partialX Φ p + u_x p * Φ p) p := by
        intro n
        rw [integral_indicator (measurableSet_Ioi.prod MeasurableSet.univ),
            Measure.restrict_restrict (measurableSet_Ioi.prod MeasurableSet.univ), halfPlane,
            Set.inter_eq_left.mpr (Set.prod_mono (show Ioi (εs n) ⊆ Ioi (0 : ℝ) from fun x hx => show 0 < x by linarith [hx.out, hε_pos n]) Set.Subset.rfl)]
      simp_rw [hrew]
      refine tendsto_integral_of_dominated_convergence (fun p => ‖u p * partialX Φ p + u_x p * Φ p‖)
        (fun n => (hint1.add hint2).aestronglyMeasurable.indicator (measurableSet_Ioi.prod MeasurableSet.univ))
        (hint1.add hint2).norm
        (fun n => Eventually.of_forall fun p => by
          by_cases hp : p ∈ Ioi (εs n) ×ˢ Set.univ
          · rw [Set.indicator_of_mem hp]
          · rw [Set.indicator_of_notMem hp, norm_zero]; exact norm_nonneg _)
        ?_
      rw [halfPlane, ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)]
      refine Eventually.of_forall fun p hp => ?_
      have hp0 : 0 < p.1 := hp.1
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (1 / p.1)) fun n hn => ?_
      have hlt : εs n < p.1 := by
        have hceil : 1 / p.1 ≤ (n : ℝ) := (Nat.le_ceil (1 / p.1)).trans (Nat.cast_le.mpr hn)
        have hn2 : 1 / p.1 < (n : ℝ) + 2 := by linarith
        dsimp only [εs]
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        exact (div_lt_iff₀ hp0).mp hn2 |>.trans_eq (mul_comm _ _)
      exact Set.indicator_of_mem (show p ∈ Ioi (εs n) ×ˢ Set.univ from ⟨hlt, trivial⟩) _
    have hrhs_lim : Tendsto (fun n : ℕ => -(∫ y : ℝ, u (εs n, y) * Φ (εs n, y)))
        atTop (𝓝 (-(∫ y : ℝ, g y * Φ (0, y)))) := by
      refine Tendsto.neg ?_
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have h1 := Metric.tendsto_nhds.mp ((tendsto_l1_mollify_ρt hg).comp hε_lim)
        (δ / (2 * (MΦ + 1))) (by positivity)
      have h2 : ∀ᶠ n : ℕ in atTop, εs n * Mpx * (∫ y : ℝ, |g y|) < δ / 2 := by
        have hlim0 : Tendsto (fun n : ℕ => εs n * Mpx * (∫ y : ℝ, |g y|)) atTop (𝓝 0) := by
          have h0 : Tendsto εs atTop (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin hε_lim
          simpa [zero_mul] using (h0.mul_const Mpx).mul_const (∫ y : ℝ, |g y|)
        exact hlim0.eventually (gt_mem_nhds (half_pos hδ))
      filter_upwards [h1, h2] with n hn1 hn2
      have hη1 : η (εs n) = 1 := η_eq_one_of_abs_le (by rw [abs_of_pos (hε_pos n)]; exact (hε_lt1 n).le)
      have hu_eq : ∀ y : ℝ, u (εs n, y) = v (εs n, y) := fun y => by simp [u, hη1]
      have hv_int : Integrable (fun y : ℝ => v (εs n, y)) volume := by
        have hm : AEStronglyMeasurable (fun y : ℝ => v (εs n, y)) volume :=
          (hcv.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hε_pos n, trivial⟩).aestronglyMeasurable
        refine ⟨hm, ?_⟩
        change ∫⁻ y : ℝ, ‖v (εs n, y)‖ₑ < ⊤
        have hle := scaledConv_lintegral_y_le 1 le_rfl ρt_contDiff.continuous hg (hε_pos n)
        simp only [Nat.sub_self, pow_zero, ENNReal.ofReal_one, div_one] at hle
        exact lt_of_le_of_lt hle (ENNReal.mul_lt_top integrable_ρt.2 hg.2)
      have hintA : Integrable (fun y : ℝ => u (εs n, y) * Φ (εs n, y)) volume :=
        (hv_int.norm.const_mul MΦ).mono'
          ((hcu.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hε_pos n, trivial⟩).aestronglyMeasurable.mul
            (hΦcd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun y => by rw [hu_eq y, Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMΦ _) (abs_nonneg _) |>.trans_eq (mul_comm _ _))
      have hintB : Integrable (fun y : ℝ => g y * Φ (0, y)) volume :=
        (hg.norm.const_mul MΦ).mono'
          (hg.aestronglyMeasurable.mul (hΦcd.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMΦ _) (abs_nonneg _) |>.trans_eq (mul_comm _ _))
      have hlip : ∀ y : ℝ, |Φ (εs n, y) - Φ (0, y)| ≤ εs n * Mpx := fun y => by
        have hd : ∀ t ∈ uIcc (0 : ℝ) (εs n), HasDerivAt (fun s => Φ (s, y)) (partialX Φ (t, y)) t := fun t _ =>
          (((hΦcd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp)).differentiableAt).hasDerivAt
        have hc : ContinuousOn (fun t => partialX Φ (t, y)) (uIcc (0 : ℝ) (εs n)) :=
          (hpx_c.comp (continuous_id.prodMk continuous_const)).continuousOn
        rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
        calc |∫ t in (0 : ℝ)..(εs n), partialX Φ (t, y)|
            ≤ ∫ t in (0 : ℝ)..(εs n), |partialX Φ (t, y)| := intervalIntegral.abs_integral_le_integral_abs (hε_pos n).le
          _ ≤ ∫ _ in (0 : ℝ)..(εs n), Mpx :=
              intervalIntegral.integral_mono_on (hε_pos n).le (hc.abs.intervalIntegrable)
                intervalIntegrable_const fun t _ => hMpx (t, y)
          _ = εs n * Mpx := by simp [smul_eq_mul]
      rw [Real.dist_eq, ← integral_sub hintA hintB]
      calc |∫ y : ℝ, (u (εs n, y) * Φ (εs n, y) - g y * Φ (0, y))|
          ≤ ∫ y : ℝ, |u (εs n, y) * Φ (εs n, y) - g y * Φ (0, y)| := abs_integral_le_integral_abs
        _ ≤ ∫ y : ℝ, (MΦ * |v (εs n, y) - g y| + (εs n * Mpx) * |g y|) := by
            refine integral_mono (hintA.sub hintB).abs
              (((hv_int.sub hg).abs.const_mul MΦ).add (hg.abs.const_mul (εs n * Mpx))) fun y => ?_
            have hdecomp : u (εs n, y) * Φ (εs n, y) - g y * Φ (0, y) =
                (v (εs n, y) - g y) * Φ (εs n, y) + g y * (Φ (εs n, y) - Φ (0, y)) := by
              rw [hu_eq y]; ring
            rw [hdecomp]
            calc |(v (εs n, y) - g y) * Φ (εs n, y) + g y * (Φ (εs n, y) - Φ (0, y))|
                ≤ |(v (εs n, y) - g y) * Φ (εs n, y)| + |g y * (Φ (εs n, y) - Φ (0, y))| := abs_add_le _ _
              _ = |v (εs n, y) - g y| * |Φ (εs n, y)| + |g y| * |Φ (εs n, y) - Φ (0, y)| := by rw [abs_mul, abs_mul]
              _ ≤ |v (εs n, y) - g y| * MΦ + |g y| * (εs n * Mpx) :=
                  add_le_add (mul_le_mul_of_nonneg_left (hMΦ _) (abs_nonneg _))
                    (mul_le_mul_of_nonneg_left (hlip y) (abs_nonneg _))
              _ = MΦ * |v (εs n, y) - g y| + (εs n * Mpx) * |g y| := by ring
        _ = MΦ * (∫ y : ℝ, |v (εs n, y) - g y|) + εs n * Mpx * (∫ y : ℝ, |g y|) := by
            have hadd := integral_add ((hv_int.sub hg).abs.const_mul MΦ) (hg.abs.const_mul (εs n * Mpx))
            dsimp only [Pi.add_apply, Pi.sub_apply] at hadd
            rw [hadd, integral_const_mul, integral_const_mul]
        _ < δ / 2 + δ / 2 := by
            dsimp only [Function.comp_def] at hn1
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hn1
            have hterm1 : MΦ * (∫ y : ℝ, |v (εs n, y) - g y|) < δ / 2 := by
              have hle : MΦ * (∫ y : ℝ, |v (εs n, y) - g y|) ≤ (MΦ + 1) * (∫ y : ℝ, |v (εs n, y) - g y|) :=
                mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ => abs_nonneg _)
              have hlt : (MΦ + 1) * (∫ y : ℝ, |v (εs n, y) - g y|) < (MΦ + 1) * (δ / (2 * (MΦ + 1))) :=
                mul_lt_mul_of_pos_left hn1 (by linarith)
              have heq : (MΦ + 1) * (δ / (2 * (MΦ + 1))) = δ / 2 := by field_simp [(by linarith : MΦ + 1 ≠ 0)]
              linarith
            linarith
        _ = δ := add_halves δ
    have hseq_eq : ∀ n : ℕ,
        ∫ p in Ioi (εs n) ×ˢ Set.univ, (u p * partialX Φ p + u_x p * Φ p) =
          -(∫ y : ℝ, u (εs n, y) * Φ (εs n, y)) :=
      fun n => hibp_x_eps hcu hcux hu_int hux_int hu_dx Φ hΦcd hΦsupp (hε_pos n)
    have hfin := tendsto_nhds_unique (hlhs_lim.congr fun n => hseq_eq n) hrhs_lim
    rw [integral_add hint1 hint2] at hfin
    linarith
  -- Assemble InW21WithTrace u g
  have hW21 : InW21WithTrace u g := by
    refine ⟨hu_int, hg, u_x, u_y, u_xx, u_xy, u_yy, hux_int, huy_int, huxx_int, huxy_int, huyy_int,
      htrace_u, fun Φ hΦcd hΦsupp hΦsub => ?_⟩
    exact ⟨hibp_y hcu hcuy hu_int huy_int hu_dy Φ hΦcd hΦsupp,
      hibp_x_int hcux hcuxx hux_int huxx_int hux_dx Φ hΦcd hΦsupp hΦsub,
      hibp_y hcux hcuxy hux_int huxy_int hux_dy Φ hΦcd hΦsupp,
      hibp_x_int hcuy hcuxy huy_int huxy_int huy_dx Φ hΦcd hΦsupp hΦsub,
      hibp_y hcuy hcuyy huy_int huyy_int huy_dy Φ hΦcd hΦsupp⟩
  -- Also prove InW11 g using g'(y) = -∫ t in Ioc 0 2, u_xy (t, y)
  have hW11 : InW11 g := by
    let g' : ℝ → ℝ := fun y => -(∫ t in Ioc (0 : ℝ) 2, u_xy (t, y))
    have huxy_sub : IntegrableOn u_xy (Ioc (0 : ℝ) 2 ×ˢ Set.univ) volume :=
      huxy_int.mono_set (Set.prod_mono Set.Ioc_subset_Ioi_self Set.Subset.rfl)
    have huxy_prod : Integrable u_xy ((volume.restrict (Ioc (0 : ℝ) 2)).prod volume) := by
      rw [volume_prod_restrict_univ]; exact huxy_sub
    have hg'_int : Integrable g' volume := huxy_prod.integral_prod_right.neg
    refine ⟨hg, g', hg'_int, fun φ hφcd hφsupp => ?_⟩
    obtain ⟨Mφ, hMφ0, hMφ⟩ := exists_bound_of_hasCompactSupport hφcd.continuous hφsupp
    obtain ⟨Mφ', hMφ'0, hMφ'⟩ := exists_bound_of_hasCompactSupport (contDiff_deriv_infty hφcd).continuous hφsupp.deriv
    let εs : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
    have hε_pos : ∀ n : ℕ, 0 < εs n := fun n => by positivity
    have hε_lt1 : ∀ n : ℕ, εs n < 1 := fun n => by
      dsimp only [εs]; rw [div_lt_one (by positivity)]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hε_lim : Tendsto εs atTop (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => hε_pos n⟩
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h.congr fun n => ?_
      dsimp only [Function.comp_def, εs]; push_cast; ring_nf
    -- For each n, 1D IBP gives ∫ u(ε_n, y) φ'(y) dy = -∫ u_y(ε_n, y) φ(y) dy
    have hibp_n : ∀ n : ℕ, ∫ y : ℝ, u (εs n, y) * deriv φ y = -(∫ y : ℝ, u_y (εs n, y) * φ y) := by
      intro n
      have hε := hε_pos n
      have hderiv : ∀ y : ℝ, HasDerivAt (fun t => u (εs n, t) * φ t)
          (u_y (εs n, y) * φ y + u (εs n, y) * deriv φ y) y := fun y =>
        (hu_dy hε y).mul ((hφcd.differentiable (by simp)).differentiableAt.hasDerivAt)
      have hcd1 : ContDiff ℝ 1 (fun t => u (εs n, t) * φ t) := by
        rw [show (1 : WithTop ℕ∞) = 0 + 1 by norm_num, contDiff_succ_iff_deriv]
        refine ⟨fun y => (hderiv y).differentiableAt, fun h => by simp at h, ?_⟩
        have hdeq : deriv (fun t => u (εs n, t) * φ t) = fun y => u_y (εs n, y) * φ y + u (εs n, y) * deriv φ y := by
          ext y; exact (hderiv y).deriv
        rw [hdeq, contDiff_zero]
        exact ((hcuy.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hε, trivial⟩).mul hφcd.continuous).add
          ((hcu.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hε, trivial⟩).mul
            (contDiff_deriv_infty hφcd).continuous)
      have hsupp : HasCompactSupport (fun t => u (εs n, t) * φ t) := hφsupp.mul_left
      have h0 := integral_deriv_eq_zero_of_hasCompactSupport hcd1 hsupp
      have hdeq : deriv (fun t => u (εs n, t) * φ t) = fun y => u_y (εs n, y) * φ y + u (εs n, y) * deriv φ y := by
        ext y; exact (hderiv y).deriv
      rw [hdeq] at h0
      have hintA : Integrable (fun y : ℝ => u_y (εs n, y) * φ y) volume :=
        ((hcuy.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hε, trivial⟩).mul
          hφcd.continuous).integrable_of_hasCompactSupport hφsupp.mul_left
      have hintB : Integrable (fun y : ℝ => u (εs n, y) * deriv φ y) volume :=
        ((hcu.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hε, trivial⟩).mul
          (contDiff_deriv_infty hφcd).continuous).integrable_of_hasCompactSupport hφsupp.deriv.mul_left
      rw [integral_add hintA hintB] at h0
      linarith
    -- LHS converges to ∫ g * deriv φ
    have hlhs : Tendsto (fun n : ℕ => ∫ y : ℝ, u (εs n, y) * deriv φ y) atTop (𝓝 (∫ y : ℝ, g y * deriv φ y)) := by
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have h1 := Metric.tendsto_nhds.mp ((tendsto_l1_mollify_ρt hg).comp hε_lim)
        (δ / (Mφ' + 1)) (by positivity)
      filter_upwards [h1] with n hn1
      have hη1 : η (εs n) = 1 := η_eq_one_of_abs_le (by rw [abs_of_pos (hε_pos n)]; exact (hε_lt1 n).le)
      have hu_eq : ∀ y : ℝ, u (εs n, y) = v (εs n, y) := fun y => by simp [u, hη1]
      have hv_int : Integrable (fun y : ℝ => v (εs n, y)) volume := by
        have hm : AEStronglyMeasurable (fun y : ℝ => v (εs n, y)) volume :=
          (hcv.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hε_pos n, trivial⟩).aestronglyMeasurable
        refine ⟨hm, ?_⟩
        change ∫⁻ y : ℝ, ‖v (εs n, y)‖ₑ < ⊤
        have hle := scaledConv_lintegral_y_le 1 le_rfl ρt_contDiff.continuous hg (hε_pos n)
        simp only [Nat.sub_self, pow_zero, ENNReal.ofReal_one, div_one] at hle
        exact lt_of_le_of_lt hle (ENNReal.mul_lt_top integrable_ρt.2 hg.2)
      have hintA : Integrable (fun y : ℝ => u (εs n, y) * deriv φ y) volume :=
        ((hcu.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hε_pos n, trivial⟩).mul
          (contDiff_deriv_infty hφcd).continuous).integrable_of_hasCompactSupport hφsupp.deriv.mul_left
      have hintB : Integrable (fun y : ℝ => g y * deriv φ y) volume :=
        (hg.norm.const_mul Mφ').mono'
          (hg.aestronglyMeasurable.mul (contDiff_deriv_infty hφcd).continuous.aestronglyMeasurable)
          (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMφ' y) (abs_nonneg _) |>.trans_eq (mul_comm _ _))
      rw [Real.dist_eq, ← integral_sub hintA hintB]
      calc |∫ y : ℝ, (u (εs n, y) * deriv φ y - g y * deriv φ y)|
          ≤ ∫ y : ℝ, |u (εs n, y) * deriv φ y - g y * deriv φ y| := abs_integral_le_integral_abs
        _ ≤ ∫ y : ℝ, Mφ' * |v (εs n, y) - g y| := by
            refine integral_mono (hintA.sub hintB).abs ((hv_int.sub hg).abs.const_mul Mφ') fun y => ?_
            rw [hu_eq y, ← sub_mul, abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hMφ' y) (abs_nonneg _)
        _ = Mφ' * ∫ y : ℝ, |v (εs n, y) - g y| := integral_const_mul _ _
        _ < δ := by
            dsimp only [Function.comp_def] at hn1
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hn1
            have hle : Mφ' * (∫ y : ℝ, |v (εs n, y) - g y|) ≤ (Mφ' + 1) * (∫ y : ℝ, |v (εs n, y) - g y|) :=
              mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ => abs_nonneg _)
            have hlt : (Mφ' + 1) * (∫ y : ℝ, |v (εs n, y) - g y|) < (Mφ' + 1) * (δ / (Mφ' + 1)) :=
              mul_lt_mul_of_pos_left hn1 (by linarith)
            have heq : (Mφ' + 1) * (δ / (Mφ' + 1)) = δ := by field_simp [(by linarith : Mφ' + 1 ≠ 0)]
            linarith
    -- RHS converges to -∫ g' * φ since ∫ |u_y(ε_n, y) - g' y| ≤ ∫_{(0, ε_n) × ℝ} |u_xy| → 0
    have hrhs : Tendsto (fun n : ℕ => -(∫ y : ℝ, u_y (εs n, y) * φ y)) atTop (𝓝 (-(∫ y : ℝ, g' y * φ y))) := by
      refine Tendsto.neg ?_
      have htail0 : Tendsto (fun n : ℕ => ∫ p in Ioc (0 : ℝ) (εs n) ×ˢ Set.univ, |u_xy p|) atTop (𝓝 0) := by
        have hrew : ∀ n : ℕ, (∫ p in Ioc (0 : ℝ) (εs n) ×ˢ Set.univ, |u_xy p|) =
            ∫ p in halfPlane, (Ioc (0 : ℝ) (εs n) ×ˢ Set.univ).indicator (fun p => |u_xy p|) p := by
          intro n
          rw [integral_indicator (measurableSet_Ioc.prod MeasurableSet.univ),
              Measure.restrict_restrict (measurableSet_Ioc.prod MeasurableSet.univ), halfPlane,
              Set.inter_eq_left.mpr (Set.prod_mono Set.Ioc_subset_Ioi_self Set.Subset.rfl)]
        simp_rw [hrew]
        suffices Tendsto (fun n => ∫ p in halfPlane, (Ioc (0 : ℝ) (εs n) ×ˢ Set.univ).indicator (fun p => |u_xy p|) p) atTop (𝓝 (∫ _ in halfPlane, (0 : ℝ))) by
          simpa using this
        refine tendsto_integral_of_dominated_convergence (fun p => ‖u_xy p‖)
          (fun n => huxy_int.abs.aestronglyMeasurable.indicator (measurableSet_Ioc.prod MeasurableSet.univ))
          huxy_int.norm
          (fun n => Eventually.of_forall fun p => by
            by_cases hp : p ∈ Ioc (0 : ℝ) (εs n) ×ˢ Set.univ
            · rw [Set.indicator_of_mem hp, Real.norm_eq_abs, abs_abs, Real.norm_eq_abs]
            · rw [Set.indicator_of_notMem hp, norm_zero]; exact norm_nonneg _)
          ?_
        rw [halfPlane, ae_restrict_iff' (measurableSet_Ioi.prod MeasurableSet.univ)]
        refine Eventually.of_forall fun p hp => ?_
        have hp0 : 0 < p.1 := hp.1
        refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (1 / p.1)) fun n hn => ?_
        have hlt : εs n < p.1 := by
          have hceil : 1 / p.1 ≤ (n : ℝ) := (Nat.le_ceil (1 / p.1)).trans (Nat.cast_le.mpr hn)
          have hn2 : 1 / p.1 < (n : ℝ) + 2 := by linarith
          dsimp only [εs]
          rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
          exact (div_lt_iff₀ hp0).mp hn2 |>.trans_eq (mul_comm _ _)
        exact Set.indicator_of_notMem (fun h => not_le.mpr hlt h.1.2) _
      rw [Metric.tendsto_nhds]
      intro δ hδ
      have h1 := Metric.tendsto_nhds.mp htail0 (δ / (Mφ + 1)) (by positivity)
      filter_upwards [h1] with n hn1
      have hε := hε_pos n
      have hε2 : εs n ≤ 2 := by linarith [hε_lt1 n]
      have hintA : Integrable (fun y : ℝ => u_y (εs n, y) * φ y) volume :=
        ((hcuy.comp_continuous (continuous_const.prodMk continuous_id) fun y => ⟨hε, trivial⟩).mul
          hφcd.continuous).integrable_of_hasCompactSupport hφsupp.mul_left
      have hintB : Integrable (fun y : ℝ => g' y * φ y) volume :=
        (hg'_int.norm.const_mul Mφ).mono'
          (hg'_int.aestronglyMeasurable.mul hφcd.continuous.aestronglyMeasurable)
          (Eventually.of_forall fun y => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMφ y) (abs_nonneg _) |>.trans_eq (mul_comm _ _))
      have hprod_n : Integrable (fun p : ℝ × ℝ => |u_xy p|) ((volume.restrict (Ioc (0 : ℝ) (εs n))).prod volume) := by
        rw [volume_prod_restrict_univ]
        exact (huxy_int.mono_set (Set.prod_mono Set.Ioc_subset_Ioi_self Set.Subset.rfl)).abs
      -- For a.e. y, u_y(ε_n, y) - g' y = ∫ t in Ioc 0 (ε_n), u_xy (t, y)
      have hdiff_ae : ∀ᵐ y : ℝ ∂volume, |u_y (εs n, y) - g' y| ≤ ∫ t in Ioc (0 : ℝ) (εs n), |u_xy (t, y)| := by
        filter_upwards [huxy_prod.prod_left_ae] with y hy_int
        have hsplit : (∫ t in Ioc (0 : ℝ) 2, u_xy (t, y)) =
            (∫ t in Ioc (0 : ℝ) (εs n), u_xy (t, y)) + (∫ t in Ioc (εs n) 2, u_xy (t, y)) := by
          have hunion : Ioc (0 : ℝ) (εs n) ∪ Ioc (εs n) 2 = Ioc (0 : ℝ) 2 := Set.Ioc_union_Ioc_eq_Ioc hε.le hε2
          have hdisj : Disjoint (Ioc (0 : ℝ) (εs n)) (Ioc (εs n) 2) := Set.Ioc_disjoint_Ioc_of_le le_rfl
          rw [← hunion, setIntegral_union hdisj measurableSet_Ioc
            (IntegrableOn.mono_set hy_int (Set.Ioc_subset_Ioc_right hε2))
            (IntegrableOn.mono_set hy_int (Set.Ioc_subset_Ioc_left hε.le))]
        have heq : u_y (εs n, y) - g' y = ∫ t in Ioc (0 : ℝ) (εs n), u_xy (t, y) := by
          rw [huy_ftc hε hε2 y, intervalIntegral.integral_of_le hε2]
          dsimp only [g']; linarith [hsplit]
        rw [heq]
        exact abs_integral_le_integral_abs
      rw [Real.dist_eq, ← integral_sub hintA hintB]
      calc |∫ y : ℝ, (u_y (εs n, y) * φ y - g' y * φ y)|
          ≤ ∫ y : ℝ, |u_y (εs n, y) * φ y - g' y * φ y| := abs_integral_le_integral_abs
        _ ≤ ∫ y : ℝ, Mφ * (∫ t in Ioc (0 : ℝ) (εs n), |u_xy (t, y)|) := by
            refine integral_mono_ae (hintA.sub hintB).abs (hprod_n.integral_prod_right.const_mul Mφ) ?_
            filter_upwards [hdiff_ae] with y hy
            rw [← sub_mul, abs_mul, mul_comm]
            exact mul_le_mul (hMφ y) hy (abs_nonneg _) hMφ0
        _ = Mφ * ∫ y : ℝ, ∫ t in Ioc (0 : ℝ) (εs n), |u_xy (t, y)| := integral_const_mul _ _
        _ = Mφ * ∫ p in Ioc (0 : ℝ) (εs n) ×ˢ Set.univ, |u_xy p| := by
            congr 1
            rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, integral_prod_symm _ hprod_n]
        _ < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at hn1
            have hle : Mφ * (∫ p in Ioc (0 : ℝ) (εs n) ×ˢ Set.univ, |u_xy p|) ≤
                (Mφ + 1) * (∫ p in Ioc (0 : ℝ) (εs n) ×ˢ Set.univ, |u_xy p|) :=
              mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg fun _ => abs_nonneg _)
            have hlt : (Mφ + 1) * (∫ p in Ioc (0 : ℝ) (εs n) ×ˢ Set.univ, |u_xy p|) < (Mφ + 1) * (δ / (Mφ + 1)) :=
              mul_lt_mul_of_pos_left hn1 (by linarith)
            have heq : (Mφ + 1) * (δ / (Mφ + 1)) = δ := by field_simp [(by linarith : Mφ + 1 ≠ 0)]
            linarith
    exact tendsto_nhds_unique (hlhs.congr hibp_n) hrhs
  exact ⟨⟨u, hW21⟩, hW11⟩



/-! ### Section 4: Explicit Counterexample in `W^{1,1}(ℝ) \ B^{1,1}_1(ℝ)` -/

/-- Elementary counterexample in `W^{1,1}(ℝ) \ B^{1,1}_1(ℝ)`:
    `g_ex(y) = 1 / (-log y)` on `(0, e^{-4}]`, linearly ramped down to `0` on `(e^{-4}, e^{-3}]`,
    and `0` elsewhere. -/
noncomputable def gEx (y : ℝ) : ℝ :=
  if y ≤ 0 then 0
  else if y ≤ Real.exp (-4) then 1 / (-Real.log y)
  else if y ≤ Real.exp (-3) then (1 / 4 : ℝ) * ((Real.exp (-3) - y) / (Real.exp (-3) - Real.exp (-4)))
  else 0

/-- Weak derivative of `gEx`. -/
noncomputable def gExDeriv (y : ℝ) : ℝ :=
  if y ≤ 0 then 0
  else if y < Real.exp (-4) then 1 / (y * (Real.log y) ^ 2)
  else if y < Real.exp (-3) then -(1 / 4 : ℝ) / (Real.exp (-3) - Real.exp (-4))
  else 0

private lemma exp_neg4_lt_exp_neg3 : Real.exp (-4) < Real.exp (-3) :=
  Real.exp_strictMono (by norm_num)

private lemma gEx_eq_zero_of_le_zero {y : ℝ} (hy : y ≤ 0) : gEx y = 0 := by
  unfold gEx; rw [if_pos hy]

private lemma gEx_eq_log {y : ℝ} (hy0 : 0 < y) (hy4 : y ≤ Real.exp (-4)) :
    gEx y = 1 / (-Real.log y) := by
  unfold gEx; rw [if_neg (not_le.mpr hy0), if_pos hy4]

private lemma gEx_eq_ramp {y : ℝ} (hy4 : Real.exp (-4) < y) (hy3 : y ≤ Real.exp (-3)) :
    gEx y = (1 / 4 : ℝ) * ((Real.exp (-3) - y) / (Real.exp (-3) - Real.exp (-4))) := by
  have hy0 : 0 < y := (Real.exp_pos (-4)).trans hy4
  unfold gEx; rw [if_neg (not_le.mpr hy0), if_neg (not_le.mpr hy4), if_pos hy3]

private lemma gEx_eq_zero_of_gt_exp_neg3 {y : ℝ} (hy3 : Real.exp (-3) < y) : gEx y = 0 := by
  have hy4 : Real.exp (-4) < y := exp_neg4_lt_exp_neg3.trans hy3
  have hy0 : 0 < y := (Real.exp_pos (-4)).trans hy4
  unfold gEx; rw [if_neg (not_le.mpr hy0), if_neg (not_le.mpr hy4), if_neg (not_le.mpr hy3)]

private lemma gEx_continuous : Continuous gEx := by
  rw [continuous_iff_continuousAt]
  intro y
  rcases lt_trichotomy y 0 with hy_neg | rfl | hy_pos
  · have hev : gEx =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Iio.mem_nhds hy_neg] with t ht
      exact gEx_eq_zero_of_le_zero ht.out.le
    exact continuousAt_const.congr hev.symm
  · -- Continuous at y = 0
    rw [ContinuousAt, gEx_eq_zero_of_le_zero le_rfl, Metric.tendsto_nhds]
    intro ε hε
    set δ := min (Real.exp (-4)) (Real.exp (-(1 / ε + 1)))
    have hδ_pos : 0 < δ := lt_min (Real.exp_pos _) (Real.exp_pos _)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ_pos] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [Real.dist_eq, sub_zero]
    by_cases ht0 : t ≤ 0
    · rw [gEx_eq_zero_of_le_zero ht0, abs_zero]; exact hε
    · push Not at ht0
      have ht_lt : t < δ := by rwa [abs_of_pos ht0] at ht
      have ht4 : t ≤ Real.exp (-4) := (ht_lt.trans_le (min_le_left _ _)).le
      have htε : t < Real.exp (-(1 / ε + 1)) := ht_lt.trans_le (min_le_right _ _)
      rw [gEx_eq_log ht0 ht4]
      have hlog : Real.log t < -(1 / ε + 1) := by
        rw [← Real.log_exp (-(1 / ε + 1))]
        exact Real.log_lt_log ht0 htε
      have hpos : 1 / ε < -Real.log t := by linarith
      have hpos' : 0 < -Real.log t := (by positivity : (0 : ℝ) < 1 / ε).trans hpos
      rw [abs_of_pos (div_pos one_pos hpos'), div_lt_iff₀ hpos']
      have := (div_lt_iff₀ hε).mp hpos
      linarith
  · rcases lt_trichotomy y (Real.exp (-4)) with hy4 | rfl | hy4
    · have hcont : ContinuousAt (fun t : ℝ => 1 / (-Real.log t)) y := by
        have hlog_ne : -Real.log y ≠ 0 := by
          have : Real.log y < -4 := by
            rw [← Real.log_exp (-4)]; exact Real.log_lt_log hy_pos hy4
          linarith
        exact continuousAt_const.div (Real.continuousAt_log hy_pos.ne').neg hlog_ne
      have hev : gEx =ᶠ[𝓝 y] fun t : ℝ => 1 / (-Real.log t) := by
        filter_upwards [isOpen_Ioo.mem_nhds ⟨hy_pos, hy4⟩] with t ht
        exact gEx_eq_log ht.1 ht.2.le
      exact hcont.congr hev.symm
    · -- Continuous at y = exp (-4)
      have hval : gEx (Real.exp (-4)) = 1 / 4 := by
        rw [gEx_eq_log (Real.exp_pos _) le_rfl, Real.log_exp]; norm_num
      have hleft : ContinuousWithinAt gEx (Iic (Real.exp (-4))) (Real.exp (-4)) := by
        have hcont : ContinuousAt (fun t : ℝ => 1 / (-Real.log t)) (Real.exp (-4)) := by
          have hne : -Real.log (Real.exp (-4)) ≠ 0 := by rw [Real.log_exp]; norm_num
          exact continuousAt_const.div (Real.continuousAt_log (Real.exp_pos _).ne').neg hne
        refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ (by rw [hval, Real.log_exp]; norm_num)
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds (Real.exp_pos (-4))), self_mem_nhdsWithin] with t ht0 ht4
        exact gEx_eq_log ht0 ht4
      have hright : ContinuousWithinAt gEx (Ici (Real.exp (-4))) (Real.exp (-4)) := by
        have hcont : ContinuousAt (fun t : ℝ => (1 / 4 : ℝ) * ((Real.exp (-3) - t) / (Real.exp (-3) - Real.exp (-4)))) (Real.exp (-4)) :=
          continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).div_const _)
        have hne : Real.exp (-3) - Real.exp (-4) ≠ 0 := sub_ne_zero.mpr exp_neg4_lt_exp_neg3.ne'
        have heq_at : gEx (Real.exp (-4)) = (1 / 4 : ℝ) * ((Real.exp (-3) - Real.exp (-4)) / (Real.exp (-3) - Real.exp (-4))) := by
          rw [hval, div_self hne, mul_one]
        refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ heq_at
        filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds exp_neg4_lt_exp_neg3), self_mem_nhdsWithin] with t ht3 ht4
        rcases eq_or_lt_of_le ht4.out with rfl | hlt
        · exact heq_at
        · exact gEx_eq_ramp hlt ht3.out.le
      exact continuousAt_iff_continuous_left'_right'.mpr
        ⟨hleft.mono Iio_subset_Iic_self, hright.mono Ioi_subset_Ici_self⟩
    · rcases lt_trichotomy y (Real.exp (-3)) with hy3 | rfl | hy3
      · have hcont : ContinuousAt (fun t : ℝ => (1 / 4 : ℝ) * ((Real.exp (-3) - t) / (Real.exp (-3) - Real.exp (-4)))) y :=
          continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).div_const _)
        have hev : gEx =ᶠ[𝓝 y] fun t : ℝ => (1 / 4 : ℝ) * ((Real.exp (-3) - t) / (Real.exp (-3) - Real.exp (-4))) := by
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hy4, hy3⟩] with t ht
          exact gEx_eq_ramp ht.1 ht.2.le
        exact hcont.congr hev.symm
      · -- Continuous at y = exp (-3)
        have hval : gEx (Real.exp (-3)) = 0 := by
          rw [gEx_eq_ramp exp_neg4_lt_exp_neg3 le_rfl]; simp
        have hleft : ContinuousWithinAt gEx (Iic (Real.exp (-3))) (Real.exp (-3)) := by
          have hcont : ContinuousAt (fun t : ℝ => (1 / 4 : ℝ) * ((Real.exp (-3) - t) / (Real.exp (-3) - Real.exp (-4)))) (Real.exp (-3)) :=
            continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).div_const _)
          refine hcont.continuousWithinAt.congr_of_eventuallyEq ?_ (by rw [hval]; simp)
          filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds exp_neg4_lt_exp_neg3), self_mem_nhdsWithin] with t ht4 ht3
          exact gEx_eq_ramp ht4 ht3
        have hright : ContinuousWithinAt gEx (Ici (Real.exp (-3))) (Real.exp (-3)) := by
          refine continuousWithinAt_const.congr_of_eventuallyEq ?_ hval
          filter_upwards [self_mem_nhdsWithin] with t ht3
          rcases eq_or_lt_of_le ht3.out with rfl | hlt
          · exact hval
          · exact gEx_eq_zero_of_gt_exp_neg3 hlt
        exact continuousAt_iff_continuous_left'_right'.mpr
          ⟨hleft.mono Iio_subset_Iic_self, hright.mono Ioi_subset_Ici_self⟩
      · have hev : gEx =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
          filter_upwards [isOpen_Ioi.mem_nhds hy3] with t ht
          exact gEx_eq_zero_of_gt_exp_neg3 ht.out
        exact continuousAt_const.congr hev.symm

private lemma gEx_hasCompactSupport : HasCompactSupport gEx := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := Real.exp (-3))) ?_
  intro y hy
  by_contra hnot
  apply hy
  simp only [Set.mem_Icc, not_and_or, not_le] at hnot
  rcases hnot with h | h
  · exact gEx_eq_zero_of_le_zero h.le
  · exact gEx_eq_zero_of_gt_exp_neg3 h

private lemma gEx_inW11 : InW11 gEx := by
  have hg_int : Integrable gEx volume := gEx_continuous.integrable_of_hasCompactSupport gEx_hasCompactSupport
  have hlog_deriv : ∀ t ∈ Ioo (0 : ℝ) (Real.exp (-4)),
      HasDerivAt (fun x => 1 / (-Real.log x)) (1 / (t * (Real.log t) ^ 2)) t := by
    intro t ht
    have hlog_lt : Real.log t < -4 := by
      rw [← Real.log_exp (-4)]; exact Real.log_lt_log ht.1 ht.2
    have hlog_ne : Real.log t ≠ 0 := by linarith
    have h1 : HasDerivAt (fun x => -Real.log x) (-(t⁻¹)) t := (Real.hasDerivAt_log ht.1.ne').neg
    have h2 := (hasDerivAt_const t (1 : ℝ)).div h1 (neg_ne_zero.mpr hlog_ne)
    refine h2.congr_deriv ?_
    field_simp [ht.1.ne', hlog_ne]; ring
  have hderiv_nonneg_Ioo : ∀ t ∈ Ioo (0 : ℝ) (Real.exp (-4)), 0 ≤ 1 / (t * (Real.log t) ^ 2) :=
    fun t ht => div_nonneg zero_le_one (mul_nonneg ht.1.le (sq_nonneg _))
  -- Integrability of gExDeriv on (0, e^{-4}) via monotone convergence on (ε_n, e^{-4})
  have hIoo_int : IntegrableOn gExDeriv (Ioo (0 : ℝ) (Real.exp (-4))) volume := by
    have hmeas : AEStronglyMeasurable gExDeriv (volume.restrict (Ioo (0 : ℝ) (Real.exp (-4)))) := by
      have hc : ContinuousOn (fun t : ℝ => 1 / (t * (Real.log t) ^ 2)) (Ioo (0 : ℝ) (Real.exp (-4))) := by
        intro t ht
        have hlog_lt : Real.log t < -4 := by rw [← Real.log_exp (-4)]; exact Real.log_lt_log ht.1 ht.2
        have hne : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht.1.ne' (pow_ne_zero 2 (by linarith))
        exact (continuousAt_const.div (continuousAt_id.mul ((Real.continuousAt_log ht.1.ne').pow 2)) hne).continuousWithinAt
      have heq : EqOn gExDeriv (fun t : ℝ => 1 / (t * (Real.log t) ^ 2)) (Ioo (0 : ℝ) (Real.exp (-4))) := by
        intro t ht; unfold gExDeriv; rw [if_neg (not_le.mpr ht.1), if_pos ht.2]
      exact (hc.congr heq).aestronglyMeasurable measurableSet_Ioo
    refine ⟨hmeas, ?_⟩
    -- Exhaust (0, e^{-4}) by Ioc (e^{-4} / (n + 2)) (e^{-4})
    set a := Real.exp (-4)
    have ha : 0 < a := Real.exp_pos (-4)
    set ε : ℕ → ℝ := fun n => a / (n + 2)
    have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
    have hε_lt : ∀ n, ε n < a := fun n => by
      dsimp only [ε]; rw [div_lt_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hmono : Monotone fun n => (Ioc (ε n) a).indicator (fun t => ‖gExDeriv t‖ₑ) := by
      intro m n hmn t
      dsimp only
      by_cases ht : t ∈ Ioc (ε m) a
      · have hle : ε n ≤ ε m := by
          dsimp only [ε]
          exact div_le_div_of_nonneg_left ha.le (by positivity) (by linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hmn])
        rw [Set.indicator_of_mem ht, Set.indicator_of_mem (show t ∈ Ioc (ε n) a from ⟨hle.trans_lt ht.1, ht.2⟩)]
      · rw [Set.indicator_of_notMem ht]; exact bot_le
    have hsup : ∀ t ∈ Ioo (0 : ℝ) a, ‖gExDeriv t‖ₑ = ⨆ n : ℕ, (Ioc (ε n) a).indicator (fun s => ‖gExDeriv s‖ₑ) t := by
      intro t ht
      apply le_antisymm
      · obtain ⟨n, hn⟩ := exists_nat_gt (a / t)
        have hlt : ε n < t := by
          dsimp only [ε]; rw [div_lt_iff₀ (by positivity)]
          have := (div_lt_iff₀ ht.1).mp hn
          nlinarith
        exact le_iSup_of_le n (by rw [Set.indicator_of_mem (show t ∈ Ioc (ε n) a from ⟨hlt, ht.2.le⟩)])
      · refine iSup_le fun n => ?_
        by_cases h : t ∈ Ioc (ε n) a
        · rw [Set.indicator_of_mem h]
        · rw [Set.indicator_of_notMem h]; exact bot_le
    have h_eq : ∫⁻ t in Ioo (0 : ℝ) a, ‖gExDeriv t‖ₑ =
        ⨆ n : ℕ, ∫⁻ t in Ioo (0 : ℝ) a, (Ioc (ε n) a).indicator (fun s => ‖gExDeriv s‖ₑ) t := by
      rw [← lintegral_iSup' (fun n => hmeas.enorm.indicator measurableSet_Ioc) (Eventually.of_forall fun t m n h => hmono h t)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => hsup t ht
    change (∫⁻ t in Ioo (0 : ℝ) a, ‖gExDeriv t‖ₑ) < ⊤
    rw [h_eq]
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := (1 / 4 : ℝ)))
    have h1 : ∫⁻ t in Ioo (0 : ℝ) a, (Ioc (ε n) a).indicator (fun s => ‖gExDeriv s‖ₑ) t =
        ∫⁻ t in Ioo (ε n) a, ‖1 / (t * (Real.log t) ^ 2)‖ₑ := by
      rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
      have hinter : Ioc (ε n) a ∩ Ioo (0 : ℝ) a = Ioo (ε n) a := by
        ext t; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo]
        exact ⟨fun h => ⟨h.1.1, h.2.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, ⟨(hε_pos n).trans h.1, h.2⟩⟩⟩
      rw [hinter]
      refine setLIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have ht0 : 0 < t := (hε_pos n).trans ht.1
      unfold gExDeriv; rw [if_neg (not_le.mpr ht0), if_pos ht.2]
    rw [h1]
    have hcont_Icc : ContinuousOn (fun t : ℝ => 1 / (t * (Real.log t) ^ 2)) (Icc (ε n) a) := by
      intro t ht
      have ht0 : 0 < t := (hε_pos n).trans_le ht.1
      have hlog_le : Real.log t ≤ -4 := by rw [← Real.log_exp (-4)]; exact Real.log_le_log ht0 ht.2
      have hne : t * (Real.log t) ^ 2 ≠ 0 := mul_ne_zero ht0.ne' (pow_ne_zero 2 (by linarith))
      exact (continuousAt_const.div (continuousAt_id.mul ((Real.continuousAt_log ht0.ne').pow 2)) hne).continuousWithinAt
    have hint_n : IntegrableOn (fun t : ℝ => 1 / (t * (Real.log t) ^ 2)) (Ioo (ε n) a) volume :=
      (hcont_Icc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_norm_eq_lintegral_enorm hint_n]
    refine ENNReal.ofReal_le_ofReal ?_
    have habs : ∫ t in Ioo (ε n) a, ‖1 / (t * (Real.log t) ^ 2)‖ = ∫ t in Ioc (ε n) a, 1 / (t * (Real.log t) ^ 2) := by
      rw [integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hderiv_nonneg_Ioo t ⟨(hε_pos n).trans ht.1, ht.2⟩)]
    rw [habs, ← intervalIntegral.integral_of_le (hε_lt n).le]
    have hftc : ∫ t in (ε n)..a, 1 / (t * (Real.log t) ^ 2) = 1 / (-Real.log a) - 1 / (-Real.log (ε n)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => 1 / (-Real.log t)) (fun t ht => ?_)
        (hcont_Icc.intervalIntegrable_of_Icc (hε_lt n).le)
      rw [Set.uIcc_of_le (hε_lt n).le] at ht
      have ht0 : 0 < t := (hε_pos n).trans_le ht.1
      have hlog_le : Real.log t ≤ -4 := by rw [← Real.log_exp (-4)]; exact Real.log_le_log ht0 ht.2
      have hlog_ne : Real.log t ≠ 0 := by linarith
      have h1' : HasDerivAt (fun x => -Real.log x) (-(t⁻¹)) t := (Real.hasDerivAt_log ht0.ne').neg
      refine ((hasDerivAt_const t (1 : ℝ)).div h1' (neg_ne_zero.mpr hlog_ne)).congr_deriv ?_
      field_simp [ht0.ne', hlog_ne]; ring
    rw [hftc]
    have hloga : 1 / (-Real.log a) = 1 / 4 := by dsimp only [a]; rw [Real.log_exp]; norm_num
    have hlogε : 0 ≤ 1 / (-Real.log (ε n)) := by
      have : Real.log (ε n) < -4 := by rw [← Real.log_exp (-4)]; exact Real.log_lt_log (hε_pos n) (hε_lt n)
      exact div_nonneg zero_le_one (by linarith)
    linarith
  -- Integrability of gExDeriv on (e^{-4}, e^{-3})
  have hIoo2_int : IntegrableOn gExDeriv (Ioo (Real.exp (-4)) (Real.exp (-3))) volume := by
    have heq : EqOn gExDeriv (fun _ => -(1 / 4 : ℝ) / (Real.exp (-3) - Real.exp (-4)))
        (Ioo (Real.exp (-4)) (Real.exp (-3))) := by
      intro t ht
      have ht0 : 0 < t := (Real.exp_pos (-4)).trans ht.1
      unfold gExDeriv; rw [if_neg (not_le.mpr ht0), if_neg (not_lt.mpr ht.1.le), if_pos ht.2]
    exact (integrableOn_const (hs := measure_Ioo_lt_top.ne)).congr_fun heq.symm measurableSet_Ioo
  -- Global integrability of gExDeriv
  have hderiv_int : Integrable gExDeriv volume := by
    have hunion : IntegrableOn gExDeriv (Ioo (0 : ℝ) (Real.exp (-4)) ∪ Ioo (Real.exp (-4)) (Real.exp (-3))) volume :=
      hIoo_int.union hIoo2_int
    have hzero_out : ∀ t ∉ Ioo (0 : ℝ) (Real.exp (-4)) ∪ Ioo (Real.exp (-4)) (Real.exp (-3)),
        t ≠ Real.exp (-4) → gExDeriv t = 0 := by
      intro t hnot hne
      simp only [Set.mem_union, Set.mem_Ioo, not_or, not_and_or, not_lt] at hnot
      by_cases ht0 : t ≤ 0
      · unfold gExDeriv; rw [if_pos ht0]
      · push Not at ht0
        have ht4 : Real.exp (-4) ≤ t := by rcases hnot.1 with h | h <;> linarith
        have ht4' : Real.exp (-4) < t := lt_of_le_of_ne ht4 hne.symm
        have ht3 : Real.exp (-3) ≤ t := by rcases hnot.2 with h | h <;> linarith
        unfold gExDeriv; rw [if_neg (not_le.mpr ht0), if_neg (not_lt.mpr ht4), if_neg (not_lt.mpr ht3)]
    have hae : gExDeriv =ᵐ[volume] (Ioo (0 : ℝ) (Real.exp (-4)) ∪ Ioo (Real.exp (-4)) (Real.exp (-3))).indicator gExDeriv := by
      have hne_ae : ∀ᵐ t : ℝ ∂volume, t ≠ Real.exp (-4) := by
        rw [ae_iff]; simp
      filter_upwards [hne_ae] with t hne
      by_cases h : t ∈ Ioo (0 : ℝ) (Real.exp (-4)) ∪ Ioo (Real.exp (-4)) (Real.exp (-3))
      · rw [Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem h]; exact hzero_out t h hne
    exact (hunion.integrable_indicator (measurableSet_Ioo.union measurableSet_Ioo)).congr hae.symm
  -- Weak derivative identity
  refine ⟨hg_int, gExDeriv, hderiv_int, fun φ hφcd hφsupp => ?_⟩
  obtain ⟨Mφ, _, hMφ⟩ := exists_bound_of_hasCompactSupport hφcd.continuous hφsupp
  obtain ⟨Mφ', _, hMφ'⟩ := exists_bound_of_hasCompactSupport (contDiff_deriv_infty hφcd).continuous hφsupp.deriv
  have hint1 : Integrable (fun y : ℝ => gEx y * deriv φ y) volume :=
    (hg_int.norm.const_mul Mφ').mono'
      (gEx_continuous.aestronglyMeasurable.mul (contDiff_deriv_infty hφcd).continuous.aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMφ' y) (abs_nonneg _) |>.trans_eq (mul_comm _ _))
  have hint2 : Integrable (fun y : ℝ => gExDeriv y * φ y) volume :=
    (hderiv_int.norm.const_mul Mφ).mono'
      (hderiv_int.aestronglyMeasurable.mul hφcd.continuous.aestronglyMeasurable)
      (Eventually.of_forall fun y => by
        rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_left (hMφ y) (abs_nonneg _) |>.trans_eq (mul_comm _ _))
  suffices h0 : ∫ y : ℝ, (gEx y * deriv φ y + gExDeriv y * φ y) = 0 by
    rw [integral_add hint1 hint2] at h0; linarith
  -- Split integral into (0, e^{-4}) and (e^{-4}, e^{-3})
  have hsplit : ∫ y : ℝ, (gEx y * deriv φ y + gExDeriv y * φ y) =
      (∫ y in Ioo (0 : ℝ) (Real.exp (-4)), (gEx y * deriv φ y + gExDeriv y * φ y)) +
      (∫ y in Ioo (Real.exp (-4)) (Real.exp (-3)), (gEx y * deriv φ y + gExDeriv y * φ y)) := by
    have hdisj : Disjoint (Ioo (0 : ℝ) (Real.exp (-4))) (Ioo (Real.exp (-4)) (Real.exp (-3))) :=
      Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2.le h2.1
    have hint12 : Integrable (fun y : ℝ => gEx y * deriv φ y + gExDeriv y * φ y) volume := hint1.add hint2
    rw [← setIntegral_union hdisj measurableSet_Ioo hint12.integrableOn hint12.integrableOn,
        ← integral_indicator (measurableSet_Ioo.union measurableSet_Ioo)]
    refine integral_congr_ae ?_
    have hne_ae : ∀ᵐ y : ℝ ∂volume, y ≠ Real.exp (-4) := by rw [ae_iff]; simp
    filter_upwards [hne_ae] with y hne
    by_cases h : y ∈ Ioo (0 : ℝ) (Real.exp (-4)) ∪ Ioo (Real.exp (-4)) (Real.exp (-3))
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      simp only [Set.mem_union, Set.mem_Ioo, not_or, not_and_or, not_lt] at h
      by_cases hy0 : y ≤ 0
      · rw [gEx_eq_zero_of_le_zero hy0]; unfold gExDeriv; rw [if_pos hy0]; ring
      · push Not at hy0
        have hy4 : Real.exp (-4) ≤ y := by rcases h.1 with h' | h' <;> linarith
        have hy4' : Real.exp (-4) < y := lt_of_le_of_ne hy4 hne.symm
        have hy3 : Real.exp (-3) ≤ y := by rcases h.2 with h' | h' <;> linarith
        by_cases hy3_eq : y = Real.exp (-3)
        · subst hy3_eq
          have hv : gEx (Real.exp (-3)) = 0 := by rw [gEx_eq_ramp exp_neg4_lt_exp_neg3 le_rfl]; simp
          rw [hv]; unfold gExDeriv; rw [if_neg (not_le.mpr (Real.exp_pos _)), if_neg (not_lt.mpr exp_neg4_lt_exp_neg3.le), if_neg (lt_irrefl _)]; ring
        · have hy3' : Real.exp (-3) < y := lt_of_le_of_ne hy3 (Ne.symm hy3_eq)
          rw [gEx_eq_zero_of_gt_exp_neg3 hy3']
          unfold gExDeriv; rw [if_neg (not_le.mpr hy0), if_neg (not_lt.mpr hy4), if_neg (not_lt.mpr hy3)]; ring
  -- Part 2: integral on (e^{-4}, e^{-3}) equals -(1/4) * φ (e^{-4})
  have hpart2 : ∫ y in Ioo (Real.exp (-4)) (Real.exp (-3)), (gEx y * deriv φ y + gExDeriv y * φ y) =
      -(1 / 4 : ℝ) * φ (Real.exp (-4)) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le exp_neg4_lt_exp_neg3.le]
    set c := Real.exp (-3) - Real.exp (-4)
    have hc : c ≠ 0 := sub_ne_zero.mpr exp_neg4_lt_exp_neg3.ne'
    set R := fun y : ℝ => (1 / 4 : ℝ) * ((Real.exp (-3) - y) / c)
    have hR_deriv : ∀ y : ℝ, HasDerivAt R (-(1 / 4 : ℝ) / c) y := fun y => by
      have h1 : HasDerivAt (fun t => Real.exp (-3) - t) (-1) y :=
        (hasDerivAt_id y).const_sub (Real.exp (-3))
      refine ((h1.div_const c).const_mul (1 / 4 : ℝ)).congr_deriv ?_
      ring
    have heq_int : ∫ y in (Real.exp (-4))..(Real.exp (-3)), (gEx y * deriv φ y + gExDeriv y * φ y) =
        ∫ y in (Real.exp (-4))..(Real.exp (-3)), (R y * deriv φ y + (-(1 / 4 : ℝ) / c) * φ y) := by
      rw [intervalIntegral.integral_of_le exp_neg4_lt_exp_neg3.le, intervalIntegral.integral_of_le exp_neg4_lt_exp_neg3.le,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      have hy0 : 0 < y := (Real.exp_pos (-4)).trans hy.1
      rw [gEx_eq_ramp hy.1 hy.2.le]
      unfold gExDeriv; rw [if_neg (not_le.mpr hy0), if_neg (not_lt.mpr hy.1.le), if_pos hy.2]
    rw [heq_int]
    have hftc : ∫ y in (Real.exp (-4))..(Real.exp (-3)), (R y * deriv φ y + (-(1 / 4 : ℝ) / c) * φ y) =
        R (Real.exp (-3)) * φ (Real.exp (-3)) - R (Real.exp (-4)) * φ (Real.exp (-4)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => R y * φ y) (fun y _ => ?_) ?_
      · have hφd := (hφcd.differentiable (by simp)).differentiableAt.hasDerivAt (x := y)
        refine ((hR_deriv y).mul hφd).congr_deriv ?_; ring
      · exact (((continuous_const.mul ((continuous_const.sub continuous_id).div_const c)).mul
          (contDiff_deriv_infty hφcd).continuous).add (continuous_const.mul hφcd.continuous)).intervalIntegrable _ _
    rw [hftc]
    have hR3 : R (Real.exp (-3)) = 0 := by dsimp only [R]; simp
    have hR4 : R (Real.exp (-4)) = 1 / 4 := by dsimp only [R, c]; rw [div_self hc, mul_one]
    rw [hR3, hR4]; ring
  -- Part 1: integral on (0, e^{-4}) equals (1/4) * φ (e^{-4}) via ε_n → 0^+
  have hpart1 : ∫ y in Ioo (0 : ℝ) (Real.exp (-4)), (gEx y * deriv φ y + gExDeriv y * φ y) =
      (1 / 4 : ℝ) * φ (Real.exp (-4)) := by
    set a := Real.exp (-4)
    have ha : 0 < a := Real.exp_pos (-4)
    set ε : ℕ → ℝ := fun n => a / (n + 2)
    have hε_pos : ∀ n, 0 < ε n := fun n => by positivity
    have hε_lt : ∀ n, ε n < a := fun n => by
      dsimp only [ε]; rw [div_lt_iff₀ (by positivity)]
      nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hε_lim : Tendsto ε atTop (𝓝 0) := by
      have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)).const_mul a
      rw [mul_zero] at h
      refine h.congr fun n => ?_
      dsimp only [Function.comp_def, ε]; push_cast; ring
    have hstep : ∀ n : ℕ, ∫ y in Ioo (ε n) a, (gEx y * deriv φ y + gExDeriv y * φ y) =
        (1 / 4 : ℝ) * φ a - gEx (ε n) * φ (ε n) := fun n => by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hε_lt n).le]
      have heq_int : ∫ y in (ε n)..a, (gEx y * deriv φ y + gExDeriv y * φ y) =
          ∫ y in (ε n)..a, (1 / (-Real.log y) * deriv φ y + 1 / (y * (Real.log y) ^ 2) * φ y) := by
        rw [intervalIntegral.integral_of_le (hε_lt n).le, intervalIntegral.integral_of_le (hε_lt n).le,
            integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
        have hy0 : 0 < y := (hε_pos n).trans hy.1
        rw [gEx_eq_log hy0 hy.2.le]
        unfold gExDeriv; rw [if_neg (not_le.mpr hy0), if_pos hy.2]
      rw [heq_int]
      have hftc : ∫ y in (ε n)..a, (1 / (-Real.log y) * deriv φ y + 1 / (y * (Real.log y) ^ 2) * φ y) =
          1 / (-Real.log a) * φ a - 1 / (-Real.log (ε n)) * φ (ε n) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => 1 / (-Real.log y) * φ y) (fun y hy => ?_) ?_
        · rw [Set.uIcc_of_le (hε_lt n).le] at hy
          have hy0 : 0 < y := (hε_pos n).trans_le hy.1
          have hlog_le : Real.log y ≤ -4 := by rw [← Real.log_exp (-4)]; exact Real.log_le_log hy0 hy.2
          have hlog_ne : Real.log y ≠ 0 := by linarith
          have h1' : HasDerivAt (fun x => -Real.log x) (-(y⁻¹)) y := (Real.hasDerivAt_log hy0.ne').neg
          have h2' : HasDerivAt (fun x => 1 / (-Real.log x)) (1 / (y * (Real.log y) ^ 2)) y := by
            refine ((hasDerivAt_const y (1 : ℝ)).div h1' (neg_ne_zero.mpr hlog_ne)).congr_deriv ?_
            field_simp [hy0.ne', hlog_ne]; ring
          have hφd := (hφcd.differentiable (by simp)).differentiableAt.hasDerivAt (x := y)
          refine (h2'.mul hφd).congr_deriv ?_; ring
        · refine ContinuousOn.intervalIntegrable_of_Icc (hε_lt n).le ?_
          intro y hy
          have hy0 : 0 < y := (hε_pos n).trans_le hy.1
          have hlog_le : Real.log y ≤ -4 := by rw [← Real.log_exp (-4)]; exact Real.log_le_log hy0 hy.2
          have hlog_ne : Real.log y ≠ 0 := by linarith
          have h1c : ContinuousAt (fun x => 1 / (-Real.log x)) y :=
            continuousAt_const.div (Real.continuousAt_log hy0.ne').neg (neg_ne_zero.mpr hlog_ne)
          have h2c : ContinuousAt (fun x => 1 / (x * (Real.log x) ^ 2)) y :=
            continuousAt_const.div (continuousAt_id.mul ((Real.continuousAt_log hy0.ne').pow 2))
              (mul_ne_zero hy0.ne' (pow_ne_zero 2 hlog_ne))
          exact ((h1c.mul (contDiff_deriv_infty hφcd).continuous.continuousAt).add
            (h2c.mul hφcd.continuous.continuousAt)).continuousWithinAt
      rw [hftc, gEx_eq_log (hε_pos n) (hε_lt n).le]
      have hloga : 1 / (-Real.log a) = 1 / 4 := by dsimp only [a]; rw [Real.log_exp]; norm_num
      rw [hloga]
    -- LHS converges to ∫ in Ioo 0 a by DCT
    have hlhs : Tendsto (fun n => ∫ y in Ioo (ε n) a, (gEx y * deriv φ y + gExDeriv y * φ y)) atTop
        (𝓝 (∫ y in Ioo (0 : ℝ) a, (gEx y * deriv φ y + gExDeriv y * φ y))) := by
      have hrew : ∀ n, ∫ y in Ioo (ε n) a, (gEx y * deriv φ y + gExDeriv y * φ y) =
          ∫ y in Ioo (0 : ℝ) a, (Ioo (ε n) a).indicator (fun y => gEx y * deriv φ y + gExDeriv y * φ y) y := fun n => by
        rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
            Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo_left (hε_pos n).le)]
      simp_rw [hrew]
      refine tendsto_integral_of_dominated_convergence (fun y => ‖gEx y * deriv φ y + gExDeriv y * φ y‖)
        (fun n => (hint1.add hint2).integrableOn.aestronglyMeasurable.indicator measurableSet_Ioo)
        (hint1.add hint2).integrableOn.norm
        (fun n => Eventually.of_forall fun y => by
          by_cases hy : y ∈ Ioo (ε n) a
          · rw [Set.indicator_of_mem hy]
          · rw [Set.indicator_of_notMem hy, norm_zero]; exact norm_nonneg _)
        ?_
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun y hy => ?_
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (a / y) + 1) fun n hn => ?_
      have hlt : ε n < y := by
        dsimp only [ε]; rw [div_lt_iff₀ (by positivity)]
        have h1 : a / y ≤ (Nat.ceil (a / y) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (a / y) : ℝ) + 1 ≤ n := by exact_mod_cast hn
        have := (div_le_iff₀ hy.1).mp (h1.trans (by linarith : (Nat.ceil (a / y) : ℝ) ≤ n))
        nlinarith [hy.1]
      exact Set.indicator_of_mem (show y ∈ Ioo (ε n) a from ⟨hlt, hy.2⟩) _
    -- RHS converges to (1/4) * φ a
    have hrhs : Tendsto (fun n => (1 / 4 : ℝ) * φ a - gEx (ε n) * φ (ε n)) atTop (𝓝 ((1 / 4 : ℝ) * φ a)) := by
      have h0 : Tendsto (fun n => gEx (ε n) * φ (ε n)) atTop (𝓝 (gEx 0 * φ 0)) :=
        (gEx_continuous.mul hφcd.continuous).continuousAt.tendsto.comp hε_lim
      rw [gEx_eq_zero_of_le_zero le_rfl, zero_mul] at h0
      simpa using tendsto_const_nhds.sub h0
    exact tendsto_nhds_unique (hlhs.congr hstep) hrhs
  rw [hsplit, hpart1, hpart2]; ring

private lemma gEx_not_inB111 : ¬ InB111 gEx := by
  intro ⟨_, hB⟩
  set c := Real.exp (-5)
  have hc_pos : 0 < c := Real.exp_pos (-5)
  have h2c_lt : 2 * c < Real.exp (-4) := by
    dsimp only [c]
    have h2e : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    have hmul : 2 * Real.exp (-5) < Real.exp 1 * Real.exp (-5) :=
      mul_lt_mul_of_pos_right h2e (Real.exp_pos (-5))
    rw [← Real.exp_add] at hmul
    norm_num at hmul
    exact hmul
  have hlog2_lt1 : Real.log 2 < 1 := by
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (by norm_num) (by linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)])
  -- Pointwise lower bound on (∫⁻ y, ‖Δ_h^2 gEx(y)‖ₑ) / ofReal (h^2) for h ∈ (0, c)
  have hpt : ∀ h ∈ Ioo (0 : ℝ) c,
      ENNReal.ofReal (1 / (10 * h * (-Real.log h))) ≤
        (∫⁻ y : ℝ, ‖gEx (y + h) - 2 * gEx y + gEx (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2) := by
    intro h hh
    have hh0 : 0 < h := hh.1
    have hhc : h < c := hh.2
    set L := -Real.log h
    have hL5 : 5 < L := by
      dsimp only [L]
      have : Real.log h < -5 := by rw [← Real.log_exp (-5)]; exact Real.log_lt_log hh0 hhc
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiff_lb : ∀ y ∈ Icc (h / 2) h, 1 / (5 * L) ≤ ‖gEx (y + h) - 2 * gEx y + gEx (y - h)‖ := by
      intro y hy
      have hy0 : 0 < y := by linarith [hy.1]
      have hy4 : y ≤ Real.exp (-4) := by linarith [hy.2, h2c_lt, hc_pos]
      have hyh0 : 0 < y + h := by linarith
      have hyh4 : y + h ≤ Real.exp (-4) := by linarith [hy.2, h2c_lt]
      have hymh : y - h ≤ 0 := by linarith [hy.2]
      rw [gEx_eq_zero_of_le_zero hymh, add_zero, gEx_eq_log hy0 hy4, gEx_eq_log hyh0 hyh4]
      have hlog_y : -Real.log y ≤ L + Real.log 2 := by
        have : Real.log (h / 2) ≤ Real.log y := Real.log_le_log (by positivity) hy.1
        rw [Real.log_div hh0.ne' (by norm_num)] at this
        dsimp only [L]; linarith
      have hlog_y_pos : 0 < -Real.log y := by
        have : Real.log y < -4 := by
          rw [← Real.log_exp (-4)]
          exact Real.log_lt_log hy0 (by linarith [hy.2, h2c_lt, hc_pos])
        linarith
      have hlog_yh : L - Real.log 2 ≤ -Real.log (y + h) := by
        have : Real.log (y + h) ≤ Real.log (2 * h) := Real.log_le_log hyh0 (by linarith [hy.2])
        rw [Real.log_mul (by norm_num) hh0.ne'] at this
        dsimp only [L]; linarith
      have hLm_pos : 0 < L - Real.log 2 := by linarith
      have hLp_pos : 0 < L + Real.log 2 := by linarith
      have h1 : 1 / (L + Real.log 2) ≤ 1 / (-Real.log y) :=
        one_div_le_one_div_of_le hlog_y_pos hlog_y
      have h2 : 1 / (-Real.log (y + h)) ≤ 1 / (L - Real.log 2) :=
        one_div_le_one_div_of_le hLm_pos hlog_yh
      have halg : 1 / (5 * L) ≤ 2 * (1 / (L + Real.log 2)) - 1 / (L - Real.log 2) := by
        rw [div_le_iff₀ (by linarith : (0 : ℝ) < 5 * L)]
        have hsub : 2 * (1 / (L + Real.log 2)) - 1 / (L - Real.log 2) =
            (L - 3 * Real.log 2) / ((L + Real.log 2) * (L - Real.log 2)) := by
          field_simp [hLp_pos.ne', hLm_pos.ne']; ring
        rw [hsub, div_mul_eq_mul_div, le_div_iff₀ (mul_pos hLp_pos hLm_pos)]
        nlinarith
      have hbound : 1 / (5 * L) ≤ 2 * (1 / (-Real.log y)) - 1 / (-Real.log (y + h)) := by linarith
      rw [Real.norm_eq_abs, abs_sub_comm]
      exact hbound.trans (le_abs_self _)
    have hlint_lb : ENNReal.ofReal (h / (10 * L)) ≤ ∫⁻ y : ℝ, ‖gEx (y + h) - 2 * gEx y + gEx (y - h)‖ₑ := by
      calc ENNReal.ofReal (h / (10 * L))
          = ENNReal.ofReal (1 / (5 * L)) * ENNReal.ofReal (h - h / 2) := by
              rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ = ∫⁻ _ in Icc (h / 2) h, ENNReal.ofReal (1 / (5 * L)) := by
              rw [setLIntegral_const, Real.volume_Icc]
        _ ≤ ∫⁻ y in Icc (h / 2) h, ‖gEx (y + h) - 2 * gEx y + gEx (y - h)‖ₑ := by
              refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun y hy => ?_)
              rw [← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (hdiff_lb y hy)
        _ ≤ ∫⁻ y : ℝ, ‖gEx (y + h) - 2 * gEx y + gEx (y - h)‖ₑ :=
              setLIntegral_le_lintegral _ _
    have hdiv : ENNReal.ofReal (1 / (10 * h * L)) = ENNReal.ofReal (h / (10 * L)) / ENNReal.ofReal (h ^ 2) := by
      rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hh0)]
      congr 1; field_simp [hh0.ne', (by linarith : L ≠ 0)]
    rw [hdiv]
    exact ENNReal.div_le_div_right hlint_lb _
  -- Show the Besov lintegral exceeds ENNReal.ofReal M for any M ≥ 0, contradicting hB < ⊤
  have hge : ∀ M : ℝ, 0 ≤ M → ENNReal.ofReal M ≤
      ∫⁻ h in Ioi (0 : ℝ), (∫⁻ y : ℝ, ‖gEx (y + h) - 2 * gEx y + gEx (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2) := by
    intro M hM
    set K := 10 * M + Real.log 5 + 1
    set ε := Real.exp (-Real.exp K)
    have hε_pos : 0 < ε := Real.exp_pos _
    have h5_lt : (5 : ℝ) < Real.exp K := by
      have hK_gt : Real.log 5 < K := by linarith
      calc (5 : ℝ) = Real.exp (Real.log 5) := (Real.exp_log (by norm_num)).symm
        _ < Real.exp K := Real.exp_strictMono hK_gt
    have hε_lt_c : ε < c := Real.exp_strictMono (by linarith)
    have hcont : ContinuousOn (fun h : ℝ => 1 / (10 * h * (-Real.log h))) (Icc ε c) := by
      intro h hh
      have hh0 : 0 < h := hε_pos.trans_le hh.1
      have hlog_le : Real.log h ≤ -5 := by rw [← Real.log_exp (-5)]; exact Real.log_le_log hh0 hh.2
      have hne : 10 * h * (-Real.log h) ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hh0.ne') (by linarith)
      exact (continuousAt_const.div ((continuousAt_const.mul continuousAt_id).mul (Real.continuousAt_log hh0.ne').neg) hne).continuousWithinAt
    have hftc : ∫ h in ε..c, 1 / (10 * h * (-Real.log h)) =
        (1 / 10 : ℝ) * (Real.log (-Real.log ε) - Real.log (-Real.log c)) := by
      have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun h => -(1 / 10 : ℝ) * Real.log (-Real.log h))
        (f' := fun h => 1 / (10 * h * (-Real.log h))) (a := ε) (b := c) (fun h hh => ?_)
        (hcont.intervalIntegrable_of_Icc hε_lt_c.le)
      · linarith
      · rw [Set.uIcc_of_le hε_lt_c.le] at hh
        have hh0 : 0 < h := hε_pos.trans_le hh.1
        have hlog_le : Real.log h ≤ -5 := by rw [← Real.log_exp (-5)]; exact Real.log_le_log hh0 hh.2
        have hlog_ne : -Real.log h ≠ 0 := by linarith
        have h1 : HasDerivAt (fun x => -Real.log x) (-(h⁻¹)) h := (Real.hasDerivAt_log hh0.ne').neg
        have h2 : HasDerivAt (fun x => Real.log (-Real.log x)) ((-Real.log h)⁻¹ * -(h⁻¹)) h := by
          simpa [Function.comp_def] using (Real.hasDerivAt_log hlog_ne).comp h h1
        refine (h2.const_mul (-(1 / 10 : ℝ))).congr_deriv ?_
        field_simp [hh0.ne', hlog_ne]
    have hint_ge : M ≤ ∫ h in ε..c, 1 / (10 * h * (-Real.log h)) := by
      rw [hftc]
      have hlogε : Real.log (-Real.log ε) = K := by
        dsimp only [ε]; rw [Real.log_exp, neg_neg, Real.log_exp]
      have hlogc : Real.log (-Real.log c) = Real.log 5 := by
        dsimp only [c]; rw [Real.log_exp]; norm_num
      rw [hlogε, hlogc]; dsimp only [K]; linarith
    have hint_on : IntegrableOn (fun h : ℝ => 1 / (10 * h * (-Real.log h))) (Ioo ε c) volume :=
      hcont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
    calc ENNReal.ofReal M
        ≤ ENNReal.ofReal (∫ h in ε..c, 1 / (10 * h * (-Real.log h))) := ENNReal.ofReal_le_ofReal hint_ge
      _ = ∫⁻ h in Ioo ε c, ‖1 / (10 * h * (-Real.log h))‖ₑ := by
            rw [intervalIntegral.integral_of_le hε_lt_c.le, integral_Ioc_eq_integral_Ioo,
                ← ofReal_integral_norm_eq_lintegral_enorm hint_on]
            congr 1
            refine setIntegral_congr_fun measurableSet_Ioo fun h hh => ?_
            have hh0 : 0 < h := hε_pos.trans hh.1
            have hlog_lt : Real.log h < -5 := by rw [← Real.log_exp (-5)]; exact Real.log_lt_log hh0 hh.2
            rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one (by nlinarith))]
      _ = ∫⁻ h in Ioo ε c, ENNReal.ofReal (1 / (10 * h * (-Real.log h))) := by
            refine setLIntegral_congr_fun measurableSet_Ioo fun h hh => ?_
            have hh0 : 0 < h := hε_pos.trans hh.1
            have hlog_lt : Real.log h < -5 := by rw [← Real.log_exp (-5)]; exact Real.log_lt_log hh0 hh.2
            rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (div_nonneg zero_le_one (by nlinarith))]
      _ ≤ ∫⁻ h in Ioo ε c, (∫⁻ y : ℝ, ‖gEx (y + h) - 2 * gEx y + gEx (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2) :=
            setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall fun h hh => hpt h ⟨hε_pos.trans hh.1, hh.2⟩)
      _ ≤ ∫⁻ h in Ioi (0 : ℝ), (∫⁻ y : ℝ, ‖gEx (y + h) - 2 * gEx y + gEx (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2) :=
            lintegral_mono_set (fun h hh => hε_pos.trans hh.1)
  have htop : (∫⁻ h in Ioi (0 : ℝ), (∫⁻ y : ℝ, ‖gEx (y + h) - 2 * gEx y + gEx (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2)) = ⊤ := by
    rw [eq_top_iff]
    by_contra hne
    set V := ∫⁻ h in Ioi (0 : ℝ), (∫⁻ y : ℝ, ‖gEx (y + h) - 2 * gEx y + gEx (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2)
    have hV_lt : V < ⊤ := hB
    have hle := hge (V.toReal + 1) (by positivity)
    have hV_eq : V = ENNReal.ofReal V.toReal := (ENNReal.ofReal_toReal hV_lt.ne).symm
    have hlt : V < ENNReal.ofReal (V.toReal + 1) := by
      have h1 : ENNReal.ofReal V.toReal < ENNReal.ofReal (V.toReal + 1) :=
        (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
      rwa [← hV_eq] at h1
    exact not_lt_of_ge hle hlt
  exact hB.ne htop

theorem exists_inW11_not_inB111 : ∃ g : ℝ → ℝ, InW11 g ∧ ¬ InB111 g :=
  ⟨gEx, gEx_inW11, gEx_not_inB111⟩

/-! ### Section 5: Unbounded Integral on `traceImage` & Final Assembly `OMA.solution` -/

/-- Any `C_c^∞(ℝ)` function belongs to `B^{1,1}_1(ℝ)`. -/
private lemma inB111_of_contDiff_compactSupport {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hfsupp : HasCompactSupport f) : InB111 f := by
  have hf_int : Integrable f volume := hf.continuous.integrable_of_hasCompactSupport hfsupp
  refine ⟨hf_int, ?_⟩
  obtain ⟨R, hR⟩ := hfsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  set R0 := max R 0
  have hf_zero : ∀ y : ℝ, R0 < |y| → f y = 0 := fun y hy => by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hle := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hle
    linarith [le_max_left R 0]
  have hf'cd : ContDiff ℝ ∞ (deriv f) := contDiff_deriv_infty hf
  have hf''cd : ContDiff ℝ ∞ (deriv (deriv f)) := contDiff_deriv_infty hf'cd
  obtain ⟨M2, hM2_0, hM2⟩ := exists_bound_of_hasCompactSupport hf''cd.continuous hfsupp.deriv.deriv
  -- Second-difference bound |f(y+h) - 2f(y) + f(y-h)| ≤ M2 * h^2
  have hdiff2 : ∀ h : ℝ, 0 < h → ∀ y : ℝ, |f (y + h) - 2 * f y + f (y - h)| ≤ M2 * h ^ 2 := by
    intro h hh y
    have hftc1 : f (y + h) - f y = ∫ t in (0 : ℝ)..h, deriv f (y + t) := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (y + t))
        (f' := fun t => deriv f (y + t)) (a := 0) (b := h)
        (fun t _ => by
          have hd := (hf.differentiable (by simp)).differentiableAt.hasDerivAt (x := y + t)
          simpa [Function.comp_def] using hd.comp t ((hasDerivAt_const t y).add (hasDerivAt_id t)))
        ((hf'cd.continuous.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      simpa using this.symm
    have hftc2 : f y - f (y - h) = ∫ t in (0 : ℝ)..h, deriv f (y - h + t) := by
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => f (y - h + t))
        (f' := fun t => deriv f (y - h + t)) (a := 0) (b := h)
        (fun t _ => by
          have hd := (hf.differentiable (by simp)).differentiableAt.hasDerivAt (x := y - h + t)
          simpa [Function.comp_def] using hd.comp t ((hasDerivAt_const t (y - h)).add (hasDerivAt_id t)))
        ((hf'cd.continuous.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
      have heq1 : y - h + h = y := by ring
      have heq2 : y - h + 0 = y - h := by ring
      rw [heq1, heq2] at this; exact this.symm
    have hcomb : f (y + h) - 2 * f y + f (y - h) =
        ∫ t in (0 : ℝ)..h, (deriv f (y + t) - deriv f (y - h + t)) := by
      have hsub : f (y + h) - 2 * f y + f (y - h) = (f (y + h) - f y) - (f y - f (y - h)) := by ring
      have hi1 : IntervalIntegrable (fun t => deriv f (y + t)) volume 0 h :=
        (hf'cd.continuous.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
      have hi2 : IntervalIntegrable (fun t => deriv f (y - h + t)) volume 0 h :=
        (hf'cd.continuous.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
      rw [hsub, hftc1, hftc2, ← intervalIntegral.integral_sub hi1 hi2]
    rw [hcomb]
    have hlip : ∀ t : ℝ, |deriv f (y + t) - deriv f (y - h + t)| ≤ M2 * h := fun t => by
      have hinner : deriv f (y + t) - deriv f (y - h + t) = ∫ s in (0 : ℝ)..h, deriv (deriv f) (y - h + t + s) := by
        have := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => deriv f (y - h + t + s))
          (f' := fun s => deriv (deriv f) (y - h + t + s)) (a := 0) (b := h)
          (fun s _ => by
            have hd := (hf'cd.differentiable (by simp)).differentiableAt.hasDerivAt (x := y - h + t + s)
            simpa [Function.comp_def] using hd.comp s ((hasDerivAt_const s (y - h + t)).add (hasDerivAt_id s)))
          ((hf''cd.continuous.comp (continuous_const.add continuous_id)).intervalIntegrable _ _)
        have e1 : y - h + t + h = y + t := by ring
        have e2 : y - h + t + 0 = y - h + t := by ring
        rw [e1, e2] at this; exact this.symm
      rw [hinner, intervalIntegral.integral_of_le hh.le]
      calc |∫ s in Ioc (0 : ℝ) h, deriv (deriv f) (y - h + t + s)|
          ≤ ∫ s in Ioc (0 : ℝ) h, |deriv (deriv f) (y - h + t + s)| := abs_integral_le_integral_abs
        _ ≤ ∫ _ in Ioc (0 : ℝ) h, M2 := by
            refine setIntegral_mono_on
              ((hf''cd.continuous.comp (continuous_const.add continuous_id)).abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun s _ => hM2 _
        _ = M2 * h := by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hh.le, sub_zero, mul_comm]
    rw [intervalIntegral.integral_of_le hh.le]
    calc |∫ t in Ioc (0 : ℝ) h, (deriv f (y + t) - deriv f (y - h + t))|
        ≤ ∫ t in Ioc (0 : ℝ) h, |deriv f (y + t) - deriv f (y - h + t)| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in Ioc (0 : ℝ) h, (M2 * h) := by
          refine setIntegral_mono_on
            (((hf'cd.continuous.comp (continuous_const.add continuous_id)).sub
              (hf'cd.continuous.comp (continuous_const.add continuous_id))).abs.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun t _ => hlip t
      _ = M2 * h ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hh.le, sub_zero]; ring
  -- Split Ioi 0 = Ioc 0 1 ∪ Ioi 1
  have hunion : Ioi (0 : ℝ) = Ioc (0 : ℝ) 1 ∪ Ioi (1 : ℝ) := (Set.Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion, lintegral_union measurableSet_Ioi (Set.disjoint_left.mpr fun x h1 h2 => not_lt.mpr h1.2 h2)]
  refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
  · -- Part 1: h ∈ (0, 1]
    have hbd1 : ∀ h ∈ Ioc (0 : ℝ) 1,
        (∫⁻ y : ℝ, ‖f (y + h) - 2 * f y + f (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2) ≤
          ENNReal.ofReal (2 * (R0 + 1) * M2) := by
      intro h hh
      have hh0 : 0 < h := hh.1
      have hh1 : h ≤ 1 := hh.2
      have hsupp_y : ∀ y : ℝ, y ∉ Icc (-(R0 + 1)) (R0 + 1) → f (y + h) - 2 * f y + f (y - h) = 0 := by
        intro y hy
        have hgt : R0 + 1 < |y| := by
          by_contra hle; push Not at hle; exact hy (abs_le.mp hle)
        have h1 : R0 < |y + h| := by
          have := abs_sub_abs_le_abs_sub y (-h)
          rw [sub_neg_eq_add, abs_neg, abs_of_pos hh0] at this; linarith
        have h2 : R0 < |y| := by linarith
        have h3 : R0 < |y - h| := by
          have := abs_sub_abs_le_abs_sub y h
          rw [abs_of_pos hh0] at this; linarith
        rw [hf_zero _ h1, hf_zero _ h2, hf_zero _ h3]; ring
      have hlint : ∫⁻ y : ℝ, ‖f (y + h) - 2 * f y + f (y - h)‖ₑ ≤
          ENNReal.ofReal (2 * (R0 + 1) * M2 * h ^ 2) := by
        calc ∫⁻ y : ℝ, ‖f (y + h) - 2 * f y + f (y - h)‖ₑ
            = ∫⁻ y in Icc (-(R0 + 1)) (R0 + 1), ‖f (y + h) - 2 * f y + f (y - h)‖ₑ := by
                rw [← lintegral_indicator measurableSet_Icc]
                refine lintegral_congr fun y => ?_
                by_cases hy : y ∈ Icc (-(R0 + 1)) (R0 + 1)
                · rw [Set.indicator_of_mem hy]
                · rw [Set.indicator_of_notMem hy, hsupp_y y hy, enorm_zero]
          _ ≤ ∫⁻ _ in Icc (-(R0 + 1)) (R0 + 1), ENNReal.ofReal (M2 * h ^ 2) := by
                refine setLIntegral_mono_ae' measurableSet_Icc (Eventually.of_forall fun y _ => ?_)
                rw [← ofReal_norm, Real.norm_eq_abs]
                exact ENNReal.ofReal_le_ofReal (hdiff2 h hh0 y)
          _ = ENNReal.ofReal (2 * (R0 + 1) * M2 * h ^ 2) := by
                rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
                congr 1; ring
      calc (∫⁻ y : ℝ, ‖f (y + h) - 2 * f y + f (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2)
          ≤ ENNReal.ofReal (2 * (R0 + 1) * M2 * h ^ 2) / ENNReal.ofReal (h ^ 2) :=
              ENNReal.div_le_div_right hlint _
        _ = ENNReal.ofReal (2 * (R0 + 1) * M2) := by
              rw [← ENNReal.ofReal_div_of_pos (sq_pos_of_pos hh0)]
              congr 1; field_simp [hh0.ne']
    calc ∫⁻ h in Ioc (0 : ℝ) 1, (∫⁻ y : ℝ, ‖f (y + h) - 2 * f y + f (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2)
        ≤ ∫⁻ _ in Ioc (0 : ℝ) 1, ENNReal.ofReal (2 * (R0 + 1) * M2) :=
            setLIntegral_mono_ae' measurableSet_Ioc (Eventually.of_forall hbd1)
      _ < ⊤ := by
            rw [setLIntegral_const, Real.volume_Ioc]
            exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  · -- Part 2: h ∈ (1, ∞)
    set L1 := ∫⁻ y : ℝ, ‖f y‖ₑ
    have hL1_lt : L1 < ⊤ := hf_int.2
    have hbd2 : ∀ h ∈ Ioi (1 : ℝ),
        (∫⁻ y : ℝ, ‖f (y + h) - 2 * f y + f (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2) ≤
          (4 * L1) * ENNReal.ofReal (1 / h ^ 2) := by
      intro h hh
      have hh0 : 0 < h := zero_lt_one.trans hh
      have htri : ∫⁻ y : ℝ, ‖f (y + h) - 2 * f y + f (y - h)‖ₑ ≤ 4 * L1 := by
        have hle : ∀ y : ℝ, ‖f (y + h) - 2 * f y + f (y - h)‖ₑ ≤
            ‖f (y + h)‖ₑ + 2 * ‖f y‖ₑ + ‖f (y - h)‖ₑ := fun y => by
          calc ‖f (y + h) - 2 * f y + f (y - h)‖ₑ
              ≤ ‖f (y + h) - 2 * f y‖ₑ + ‖f (y - h)‖ₑ := enorm_add_le _ _
            _ ≤ (‖f (y + h)‖ₑ + ‖2 * f y‖ₑ) + ‖f (y - h)‖ₑ := by
                gcongr; exact enorm_sub_le
            _ = ‖f (y + h)‖ₑ + 2 * ‖f y‖ₑ + ‖f (y - h)‖ₑ := by
                rw [enorm_mul, show ‖(2 : ℝ)‖ₑ = 2 by rw [← ofReal_norm, Real.norm_eq_abs]; norm_num]
        calc ∫⁻ y : ℝ, ‖f (y + h) - 2 * f y + f (y - h)‖ₑ
            ≤ ∫⁻ y : ℝ, (‖f (y + h)‖ₑ + 2 * ‖f y‖ₑ + ‖f (y - h)‖ₑ) := lintegral_mono hle
          _ = (∫⁻ y : ℝ, ‖f (y + h)‖ₑ) + (∫⁻ y : ℝ, 2 * ‖f y‖ₑ) + (∫⁻ y : ℝ, ‖f (y - h)‖ₑ) := by
              have hm0 : Measurable (fun y : ℝ => ‖f y‖ₑ) := hf.continuous.measurable.enorm
              have hm1 : Measurable (fun y : ℝ => ‖f (y + h)‖ₑ) := (hf.continuous.comp (continuous_id.add continuous_const)).measurable.enorm
              have hm2 : Measurable (fun y : ℝ => ‖f (y - h)‖ₑ) := (hf.continuous.comp (continuous_id.sub continuous_const)).measurable.enorm
              have hm10 : Measurable (fun y : ℝ => ‖f (y + h)‖ₑ + 2 * ‖f y‖ₑ) := hm1.add (hm0.const_mul 2)
              rw [lintegral_add_left hm10, lintegral_add_left hm1]
          _ = 4 * L1 := by
              have h1 : ∫⁻ y : ℝ, ‖f (y + h)‖ₑ = L1 := lintegral_add_right_eq_self (fun y => ‖f y‖ₑ) h
              have h2 : ∫⁻ y : ℝ, ‖f (y - h)‖ₑ = L1 := by
                have heq : (fun y : ℝ => ‖f (y - h)‖ₑ) = fun y => ‖f (y + (-h))‖ₑ := by ext y; ring_nf
                rw [heq]; exact lintegral_add_right_eq_self (fun y => ‖f y‖ₑ) (-h)
              rw [h1, h2, lintegral_const_mul _ hf.continuous.measurable.enorm]
              calc L1 + 2 * L1 + L1 = 1 * L1 + 2 * L1 + 1 * L1 := by simp
                _ = (1 + 2 + 1) * L1 := by ring
                _ = 4 * L1 := by norm_num
      have hdiv : (4 * L1) / ENNReal.ofReal (h ^ 2) = (4 * L1) * ENNReal.ofReal (1 / h ^ 2) := by
        rw [div_eq_mul_inv, one_div, ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hh0)]
      rw [← hdiv]
      exact ENNReal.div_le_div_right htri _
    have hinv_sq : ∫⁻ h in Ioi (1 : ℝ), ENNReal.ofReal (1 / h ^ 2) < ⊤ := by
      have hmono : Monotone fun n : ℕ => (Ioc (1 : ℝ) (n + 2)).indicator (fun h => ENNReal.ofReal (1 / h ^ 2)) := by
        intro m n hmn h; dsimp only
        by_cases hh : h ∈ Ioc (1 : ℝ) (m + 2)
        · have hle : (m : ℝ) + 2 ≤ n + 2 := by linarith [show (m : ℝ) ≤ n from Nat.cast_le.mpr hmn]
          rw [Set.indicator_of_mem hh, Set.indicator_of_mem (show h ∈ Ioc (1 : ℝ) (n + 2) from ⟨hh.1, hh.2.trans hle⟩)]
        · rw [Set.indicator_of_notMem hh]; exact bot_le
      have hsup : ∀ h ∈ Ioi (1 : ℝ), ENNReal.ofReal (1 / h ^ 2) =
          ⨆ n : ℕ, (Ioc (1 : ℝ) (n + 2)).indicator (fun t => ENNReal.ofReal (1 / t ^ 2)) h := by
        intro h hh; apply le_antisymm
        · obtain ⟨n, hn⟩ := exists_nat_gt h
          exact le_iSup_of_le n (by rw [Set.indicator_of_mem (show h ∈ Ioc (1 : ℝ) (n + 2) from ⟨hh, by linarith⟩)])
        · refine iSup_le fun n => ?_
          by_cases hm : h ∈ Ioc (1 : ℝ) (n + 2)
          · rw [Set.indicator_of_mem hm]
          · rw [Set.indicator_of_notMem hm]; exact bot_le
      have h_eq : ∫⁻ h in Ioi (1 : ℝ), ENNReal.ofReal (1 / h ^ 2) =
          ⨆ n : ℕ, ∫⁻ h in Ioi (1 : ℝ), (Ioc (1 : ℝ) (n + 2)).indicator (fun t => ENNReal.ofReal (1 / t ^ 2)) h := by
        rw [← lintegral_iSup' (fun n => (by fun_prop : Measurable (fun t : ℝ => ENNReal.ofReal (1 / t ^ 2))).aemeasurable.indicator measurableSet_Ioc)
            (Eventually.of_forall fun h m n hmn => hmono hmn h)]
        exact setLIntegral_congr_fun measurableSet_Ioi hsup
      rw [h_eq]
      refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r := (1 : ℝ)))
      rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr Set.Ioc_subset_Ioi_self]
      have hn1 : (1 : ℝ) ≤ n + 2 := by linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
      have hcont : ContinuousOn (fun t : ℝ => 1 / t ^ 2) (Icc (1 : ℝ) (n + 2)) := by
        intro t ht
        have ht0 : 0 < t := zero_lt_one.trans_le ht.1
        exact (continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 ht0.ne')).continuousWithinAt
      have hint_n : IntegrableOn (fun t : ℝ => 1 / t ^ 2) (Ioc (1 : ℝ) (n + 2)) volume :=
        hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have heq_n : ∫⁻ t in Ioc (1 : ℝ) (n + 2), ENNReal.ofReal (1 / t ^ 2) =
          ENNReal.ofReal (∫ t in (1 : ℝ)..(n + 2), 1 / t ^ 2) := by
        rw [intervalIntegral.integral_of_le hn1,
            ofReal_integral_eq_lintegral_ofReal hint_n (Eventually.of_forall fun t => by positivity)]
      rw [heq_n]
      refine ENNReal.ofReal_le_ofReal ?_
      have hftc : ∫ t in (1 : ℝ)..(n + 2), 1 / t ^ 2 = -(1 / ((n : ℝ) + 2)) - -(1 / 1) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => -(1 / t)) (fun t ht => ?_)
          (hcont.intervalIntegrable_of_Icc hn1)
        rw [Set.uIcc_of_le hn1] at ht
        have ht0 : 0 < t := zero_lt_one.trans_le ht.1
        have hd := ((hasDerivAt_const t (1 : ℝ)).div (hasDerivAt_id t) ht0.ne').neg
        refine hd.congr_deriv ?_; simp only [id_eq]; field_simp [ht0.ne']; ring
      rw [hftc]
      have hpos : 0 < (1 : ℝ) / ((n : ℝ) + 2) := by positivity
      linarith
    calc ∫⁻ h in Ioi (1 : ℝ), (∫⁻ y : ℝ, ‖f (y + h) - 2 * f y + f (y - h)‖ₑ) / ENNReal.ofReal (h ^ 2)
        ≤ ∫⁻ h in Ioi (1 : ℝ), (4 * L1) * ENNReal.ofReal (1 / h ^ 2) :=
            setLIntegral_mono_ae' measurableSet_Ioi (Eventually.of_forall hbd2)
      _ = (4 * L1) * ∫⁻ h in Ioi (1 : ℝ), ENNReal.ofReal (1 / h ^ 2) :=
            lintegral_const_mul _ (by fun_prop)
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (by simp) hL1_lt) hinv_sq

theorem unbounded_integral_on_traceImage :
    ∀ R : ℝ, ∃ g ∈ traceImage, R < ∫ y : ℝ, g y := by
  intro R
  set c := max R 0 + 1
  have hcR : R < c := by linarith [le_max_left R 0]
  set g : ℝ → ℝ := fun y => c * ρ y
  have hgB : InB111 g :=
    inB111_of_contDiff_compactSupport (contDiff_const.mul ρ_contDiff) ρ_hasCompactSupport.mul_left
  have hg_tr : g ∈ traceImage := (inB111_imp_trace_and_w11 hgB).1
  refine ⟨g, hg_tr, ?_⟩
  change R < ∫ y : ℝ, c * ρ y
  rw [integral_const_mul, integral_ρ, mul_one]
  exact hcR

end OMA.P_mo_469042

theorem OMA.solution : type_of% @OMA.S_mo_469042.main := by
  have hiff : ∀ g : ℝ → ℝ, g ∈ OMA.S_mo_469042.traceImage ↔ OMA.S_mo_469042.InB111 g := fun g =>
    ⟨fun ⟨_, hu⟩ => OMA.P_mo_469042.inW21WithTrace_imp_inB111 hu,
     fun hB => (OMA.P_mo_469042.inB111_imp_trace_and_w11 hB).1⟩
  refine ⟨hiff, ?_, ?_, OMA.P_mo_469042.unbounded_integral_on_traceImage⟩
  · intro g hg
    exact (OMA.P_mo_469042.inB111_imp_trace_and_w11 ((hiff g).mp hg)).2
  · obtain ⟨g, hW11, hnotB⟩ := OMA.P_mo_469042.exists_inW11_not_inB111
    exact ⟨g, hW11, fun htr => hnotB ((hiff g).mp htr)⟩

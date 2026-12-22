/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @romechenko (upstream commit 88608306208f775f23f62e7028a8cac58a7b4ad0).
Proof from @MattGaiser (PR #187673, commit f60475eb7e050722121210b32a03b1020021ab76).
Source: https://github.com/MattGaiser/open-math-agents/blob/f60475eb7e050722121210b32a03b1020021ab76/proofs/arxiv-2410.18818.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_arxiv_2410_18818

/-
The Gauss series for the digamma function is adapted to this Mathlib version from
Mathlib pull request 43556. Copyright (c) 2026 Thomas Browning.
Released under the Apache 2.0 license. The remaining polymer argument is original.
-/
lemma ne_neg_natCast_of_pos {x : ℝ} (hx : 0 < x) (n : ℕ) : x ≠ -(n:ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) n]

namespace Real


noncomputable def digamma : ℝ → ℝ := logDeriv Gamma

theorem digamma_def : digamma = logDeriv Gamma := rfl

end Real
namespace Complex
open scoped Real
theorem digamma_apply_add_nat {s : ℂ} (hs : ∀ m : ℕ, s ≠ -m) (n : ℕ) :
    digamma (s + n) = digamma s + ∑ k ∈ .range n, (s + k)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsn (m : ℕ) : s + (n : ℂ) ≠ -(m : ℂ) := fun h ↦
      hs (m + n) (by push_cast at h ⊢; linear_combination h)
    rw [show s + ((n + 1 : ℕ) : ℂ) = (s + (n : ℂ)) + 1 by push_cast; ring,
      digamma_apply_add_one _ hsn, ih, Finset.sum_range_succ]
    ring

open scoped ComplexOrder in

theorem digamma_nat_add_one (n : ℕ) :
    digamma (n + 1) = harmonic n - Real.eulerMascheroniConstant := by
  rw [add_comm _ 1, digamma_apply_add_nat (by grind) n, digamma_one, harmonic]
  push_cast [add_comm (1 : ℂ)]
  ring
theorem digamma_ofReal {x : ℝ} : digamma x = x.digamma := by
  by_cases hx : ∀ m : ℕ, x ≠ -m
  · have hc : DifferentiableAt ℂ Gamma (x:ℂ) :=
      differentiableAt_Gamma _ (fun m => by exact_mod_cast hx m)
    have H : HasDerivAt Gamma (↑(deriv Real.Gamma x) : ℂ) (x:ℂ) :=
      by
        refine hc.hasDerivAt.congr_deriv ?_
        rw [← (funext Gamma_ofReal ▸ hc.hasDerivAt.comp_ofReal.deriv :)]
        exact (Real.differentiableAt_Gamma hx).hasDerivAt.ofReal_comp.deriv
    simp [Real.digamma_def, digamma_def, logDeriv_apply, H.deriv, ← Gamma_ofReal]
  · push Not at hx
    obtain ⟨m, rfl⟩ := hx
    simp [Real.digamma_def, digamma_def, logDeriv_apply, Real.Gamma_neg_nat_eq_zero,
      Gamma_neg_nat_eq_zero]

theorem digamma_eq_re {x : ℝ} : x.digamma = (digamma x).re := by simp [digamma_ofReal]

end Complex
namespace Real
open Complex Set
variable {x : ℝ} (hx : ∀ m : ℕ, x ≠ -m) (n : ℕ)
include hx in
theorem differentiableAt_log_Gamma : DifferentiableAt ℝ (·.Gamma.log) x :=
  (differentiableAt_log (Gamma_ne_zero hx)).comp x (differentiableAt_Gamma hx)

theorem monotoneOn_deriv_log_Gamma : MonotoneOn (deriv (·.Gamma.log)) (Ioi (0 : ℝ)) :=
  convexOn_log_Gamma.monotoneOn_deriv fun _ hx ↦
    differentiableAt_log_Gamma (ne_neg_natCast_of_pos hx)

include hx in
theorem digamma_eq_deriv_log_Gamma : digamma x = deriv (·.Gamma.log) x := by
  rw [digamma_def]
  exact (deriv_log_comp_eq_logDeriv (differentiableAt_Gamma hx) (Gamma_ne_zero hx)).symm

include hx in
theorem digamma_apply_add_one : digamma (x + 1) = digamma x + 1 / x := by
  rw [← Complex.ofReal_inj]; push_cast
  convert Complex.digamma_apply_add_one x (mod_cast hx) <;> simp [← digamma_ofReal]

theorem monotoneOn_digamma : MonotoneOn digamma (Ioi 0) :=
  monotoneOn_deriv_log_Gamma.congr fun _ _ ↦ by grind [digamma_eq_deriv_log_Gamma]


theorem digamma_le_log_le (hx : 0 < x) : digamma x ≤ x.log ∧ x.log ≤ digamma (x + 1) := by
  have : ContinuousOn (·.Gamma.log) (Icc x (x + 1)) := fun _ _ ↦
    (differentiableAt_log_Gamma (by grind [ne_neg_natCast_of_pos])).continuousAt.continuousWithinAt
  obtain ⟨c, _, hcs⟩ := exists_deriv_eq_slope (·.Gamma.log) (by linarith) this
      fun _ _ ↦
        (differentiableAt_log_Gamma (by grind [ne_neg_natCast_of_pos hx])).differentiableWithinAt
  have : x.log = deriv (·.Gamma.log) c := by grind [Gamma_add_one, log_mul, Gamma_pos_of_pos]
  rw [digamma_eq_deriv_log_Gamma (ne_neg_natCast_of_pos hx),
    digamma_eq_deriv_log_Gamma (ne_neg_natCast_of_pos (by linarith)), this]
  constructor <;> apply monotoneOn_deriv_log_Gamma <;> grind


theorem abs_digamma_sub_log_le (hx : 0 < x) : |digamma x - x.log| ≤ 1 / x := by
  grind [abs_le, digamma_apply_add_one (ne_neg_natCast_of_pos hx), digamma_le_log_le hx]

end Real
namespace Complex

open scoped Real Topology
open Filter Set

variable {s : ℂ} {x : ℝ}
def gammaAnalyticSet : Set ℂ := {s | ∀ m : ℕ, s ≠ -m}

theorem mem_gammaAnalyticSet : s ∈ gammaAnalyticSet ↔ ∀ m : ℕ, s ≠ -m := by rfl

theorem ofReal_mem_gammaAnalyticSet (hx : 0 < x) : ↑x ∈ gammaAnalyticSet := by
  simp only [mem_gammaAnalyticSet]
  exact_mod_cast (ne_neg_natCast_of_pos hx)

private theorem gammaAnalyticSet_eq_compl : gammaAnalyticSet = ((↑) '' {n : ℤ | n ≤ 0} : Set ℂ)ᶜ
    := by
  ext
  simp only [mem_gammaAnalyticSet, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, not_exists,
    not_and]
  constructor
  · rintro h n hn rfl
    obtain ⟨m, rfl⟩ := Int.exists_eq_neg_ofNat hn
    exact h m (by push_cast; ring)
  · rintro h m _
    exact h (-m) (by omega) (by push_cast; tauto)

theorem mem_gammaAnalyticSet_add_one (hs : s ∈ gammaAnalyticSet) :
    s + 1 ∈ gammaAnalyticSet := fun m _ ↦ by grind [hs (m + 1)]

theorem isOpen_gammaAnalyticSet : IsOpen gammaAnalyticSet := by
  rw [gammaAnalyticSet_eq_compl]
  exact (Complex.isClosedEmbedding_intCast.isClosedMap _ (isClosed_discrete _)).isOpen_compl

theorem isPreconnected_gammaAnalyticSet : IsPreconnected gammaAnalyticSet := by
  rw [gammaAnalyticSet_eq_compl]
  exact (Set.Countable.isConnected_compl_of_one_lt_rank (by simp)
    ((Set.to_countable _).image _)).2

theorem differentiableOn_Gamma : DifferentiableOn ℂ Gamma gammaAnalyticSet :=
  fun z hz ↦ (differentiableAt_Gamma z hz).differentiableWithinAt

theorem differentiableOn_digamma : DifferentiableOn ℂ digamma gammaAnalyticSet := by
  rw [digamma_def, logDeriv]
  intro s hs
  exact ((differentiableOn_Gamma.analyticOnNhd isOpen_gammaAnalyticSet
    s hs).deriv.differentiableAt.div (differentiableAt_Gamma s hs)
    (Gamma_ne_zero hs)).differentiableWithinAt

noncomputable def gaussTerm (s : ℂ) (n : ℕ) : ℂ := 1 / (n + 1) - 1 / (s + n)


noncomputable def gaussSeries (s : ℂ) : ℂ := -Real.eulerMascheroniConstant + ∑' n, gaussTerm s n


noncomputable def gaussErr (s : ℂ) : ℂ := digamma s - gaussSeries s

variable (hs : s ∈ gammaAnalyticSet) (hx : ↑x ∈ gammaAnalyticSet)

include hs in
theorem gaussTerm_eq (n : ℕ) : gaussTerm s n = (s - 1) / ((n + 1) * (s + n)) := by
  rw [gaussTerm, div_sub_div _ _ n.cast_add_one_ne_zero (by grind [hs n])]
  ring_nf

include hs in
theorem summable_gaussTerm : Summable (gaussTerm s) := by
  apply Summable.of_norm_bounded_eventually_nat (g := fun n : ℕ ↦ 2 * ‖s - 1‖ / n ^ 2)
  · exact ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * ‖s - 1‖)).congr fun _ ↦ by
      ring
  · filter_upwards [eventually_ge_atTop (2 * ⌈‖s‖⌉₊ + 1)] with n hn
    have : (2 * ⌈‖s‖⌉₊ + 1 : ℝ) ≤ n := mod_cast hn
    have : (0 : ℝ) < n := by linarith
    have : n / 2 ≤ ‖s + n‖ := by
      grind [add_comm, norm_sub_le_norm_add, norm_natCast, Nat.le_ceil ‖s‖]
    grw [gaussTerm_eq hs, norm_div, norm_mul, (by norm_cast : ‖(n : ℂ) + 1‖ = n + 1),
      (by nlinarith : (n + 1) * ‖s + n‖ ≥ n ^ 2 / 2)]
    ring_nf; rfl

include hs in
theorem summable_recipDiff : Summable fun k : ℕ ↦ 1 / (s + k) - 1 / (s + k + 1) :=
  ((summable_gaussTerm (mem_gammaAnalyticSet_add_one hs)).sub (summable_gaussTerm hs)).congr
    (by grind [gaussTerm])

include hs in
theorem tsum_recipTelescope : ∑' k : ℕ, (1 / (s + k) - 1 / (s + k + 1)) = 1 / s := by
  refine (hasSum_iff_tendsto_nat_of_summable_norm ?_ |>.mpr ?_).tsum_eq
  · exact summable_norm_iff.mpr (summable_recipDiff hs)
  have (n : ℕ) : ∑ k ∈ .range n, (1 / (s + k) - 1 / (s + k + 1)) = 1 / s - 1 / (s + n) := by
    grind [Finset.sum_congr, Nat.cast_zero, Finset.sum_range_sub' (fun k ↦ 1 / (s + k)) n]
  simp_rw [this]
  suffices Tendsto (fun n : ℕ ↦ (1 : ℂ) / (s + n)) atTop (𝓝 0) by
    simpa using tendsto_const_nhds.sub this
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [one_div, norm_inv]
  refine tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun n ↦ ?_)
    (tendsto_atTop_add_const_right atTop (-‖s‖) tendsto_natCast_atTop_atTop))
  grind [norm_natCast, norm_neg, norm_sub_norm_le (n : ℂ) (-s)]

include hs in

theorem gaussErr_add_one : gaussErr (s + 1) = gaussErr s := by
  have : gaussSeries (s + 1) - gaussSeries s = 1 / s := by
    simp only [gaussSeries, add_sub_add_left_eq_sub, ← Summable.tsum_sub,
      mem_gammaAnalyticSet_add_one hs, summable_gaussTerm, hs]
    convert! tsum_recipTelescope hs using 3 with k
    grind [gaussTerm]
  grind [gaussErr, digamma_apply_add_one s hs]


theorem gaussErr_natCast_add_one (n : ℕ) : gaussErr (n + 1) = 0 := by
  induction n with
  | zero => grind [gaussErr, gaussSeries, tsum_zero, gaussTerm, digamma_one]
  | succ n =>
    have : ((n : ℂ) + 1) ∈ gammaAnalyticSet := by simp [gammaAnalyticSet]; norm_cast; grind
    grind [Nat.cast_add, Nat.cast_one, gaussErr_add_one]

include hx in
theorem partialSum_gaussTerm_ofReal (N : ℕ) : ∑ k ∈ .range N, gaussTerm x k
      = digamma (N + 1) + Real.eulerMascheroniConstant - digamma (x + N) + digamma x := by
  have : harmonic N = ∑ k ∈ .range N, (1 / ((k : ℂ) + 1)) := by simp [harmonic]
  simp_rw [gaussTerm, Finset.sum_sub_distrib, digamma_nat_add_one]
  grind [digamma_apply_add_nat hx]

theorem tendsto_digamma_diff_real :
    Tendsto (fun N : ℕ ↦ (N + 1 : ℝ).digamma - (x + N : ℝ).digamma) atTop (𝓝 0) := by
  have (N) (hN : ⌈-x⌉₊ + 1 ≤ N) : 0 < x + (N : ℝ) := by
    grind [Nat.le_ceil (-x), (mod_cast hN : (⌈-x⌉₊ : ℝ) + 1 ≤ N)]
  have hA : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ).digamma - (N + 1 : ℝ).log)
      atTop (𝓝 0) := by
    have (N : ℕ) : ‖(N + 1 : ℝ).digamma - (N + 1 : ℝ).log‖ ≤ 1 / (N + 1 : ℝ) := by
      rw [Real.norm_eq_abs]; exact Real.abs_digamma_sub_log_le (by positivity)
    exact squeeze_zero_norm this (Tendsto.div_atTop tendsto_const_nhds
      (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop))
  have hB : Tendsto (fun N : ℕ ↦ (x + N).digamma - (x + N).log) atTop (𝓝 0) := by
    have : ∀ᶠ N : ℕ in atTop, ‖(x + N).digamma - (x + N).log‖ ≤ 1 / (x + N) := by
      filter_upwards [eventually_ge_atTop (⌈-x⌉₊ + 1)]
      grind [Real.norm_eq_abs, Real.abs_digamma_sub_log_le]
    exact squeeze_zero_norm' this (Tendsto.div_atTop tendsto_const_nhds
      (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop))
  have hC : Tendsto (fun N : ℕ ↦ (N + 1 : ℝ).log - (x + N).log) atTop (𝓝 0) := by
    have : Tendsto (fun N : ℕ ↦ (N + 1) / (x + N)) atTop (𝓝 1) := by
      have : Tendsto (fun N : ℕ ↦ 1 + (1 - x) / (x + N)) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (Tendsto.div_atTop tendsto_const_nhds
          (tendsto_atTop_add_const_left atTop x tendsto_natCast_atTop_atTop))
      convert this.congr' ?_
      · simp
      · filter_upwards [eventually_ge_atTop (⌈-x⌉₊ + 1)]; grind
    convert ((Real.continuousAt_log one_ne_zero).tendsto.comp this).congr' ?_
    · simp
    · filter_upwards [eventually_ge_atTop (⌈-x⌉₊ + 1)]; grind [Real.log_div]
  grind [((hA.sub hB).add hC).congr]

theorem tendsto_digamma_diff :
    Tendsto (fun N : ℕ ↦ digamma (N + 1) - digamma (x + N)) atTop (𝓝 0) := by
  refine ((continuous_ofReal.tendsto 0).comp (tendsto_digamma_diff_real (x := x))).congr ?_
  simp only [Function.comp_apply]
  push_cast
  simp [← Complex.digamma_ofReal]

include hx in

theorem gaussErr_ofReal : gaussErr x = 0 := by
  have hsum : Summable (‖gaussTerm x ·‖) := summable_norm_iff.mpr (summable_gaussTerm hx)
  suffices HasSum (gaussTerm x) (digamma x + Real.eulerMascheroniConstant) by
    grind [gaussErr, gaussSeries, HasSum.tsum_eq]
  have : (∑ k ∈ .range ·, gaussTerm x k) = fun N : ℕ ↦ (digamma (N + 1) - digamma (x + N))
      + (digamma x + Real.eulerMascheroniConstant) := by grind [partialSum_gaussTerm_ofReal hx]
  simpa [hasSum_iff_tendsto_nat_of_summable_norm hsum, this] using tendsto_digamma_diff.add_const _

theorem differentiableOn_gaussSeries : DifferentiableOn ℂ gaussSeries gammaAnalyticSet := by
  obtain ⟨g, hg⟩ : SummableLocallyUniformlyOn (fun n s ↦ gaussTerm s n) gammaAnalyticSet := by
    apply SummableLocallyUniformlyOn.of_locally_bounded_eventually isOpen_gammaAnalyticSet
    intro K hK hKc
    obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hKc.isBounded
    refine ⟨(2 * (R + 1) / · ^ 2), ?_, ?_⟩
    · apply ((Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * (R + 1))).congr
      grind
    · rw [Nat.cofinite_eq_atTop]
      filter_upwards [eventually_ge_atTop (2 * ⌈R⌉₊ + 1)] with n hn s hs
      have := hR s hs
      have : (2 * ⌈R⌉₊ + 1 : ℝ) ≤ n := mod_cast hn
      have : (0 : ℝ) < n := by grind
      rw [gaussTerm_eq (hK hs), norm_div, norm_mul]
      norm_cast; push_cast
      have : ↑n ^ 2 / 2 ≤ (↑n + 1) * ‖s + ↑n‖ := by
        have := norm_sub_le_norm_add (n : ℂ) s
        rw [norm_natCast, add_comm] at this
        nlinarith [Nat.le_ceil R]
      grw [← this]
      field_simp; grind [norm_sub_le, norm_one]
  refine ((hg.differentiableOn (Eventually.of_forall (fun _ ↦ ?_)) isOpen_gammaAnalyticSet).congr
    (fun s hs ↦ hg.tsum_eqOn hs)).const_add _
  refine DifferentiableOn.fun_sum fun n _ ↦ ?_
  simp only [gaussTerm]
  exact (differentiableOn_const _).sub
    ((differentiableOn_const _).div (by fun_prop) fun s hs ↦ by grind [hs n])


theorem analyticOnNhd_gaussErr : AnalyticOnNhd ℂ gaussErr gammaAnalyticSet :=
  (differentiableOn_digamma.sub differentiableOn_gaussSeries).analyticOnNhd
    isOpen_gammaAnalyticSet

include hs in
theorem gaussErr_eq_zero : gaussErr s = 0 := by
  have h1 : 1 ∈ gammaAnalyticSet := by simpa using ofReal_mem_gammaAnalyticSet one_pos
  have : Tendsto (fun k : ℕ ↦ ((1 + 1 / (k + 1) : ℝ) : ℂ)) atTop (𝓝[≠] 1) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · convert! (Complex.continuous_ofReal.tendsto _).comp (tendsto_const_nhds.add
        (Tendsto.div_atTop tendsto_const_nhds (tendsto_atTop_add_const_right atTop 1
        tendsto_natCast_atTop_atTop)))
      simp
    · filter_upwards
      grind [Complex.ofReal_eq_one]
  refine analyticOnNhd_gaussErr.eqOn_zero_of_preconnected_of_frequently_eq_zero
    isPreconnected_gammaAnalyticSet h1 ?_ hs
  exact this.frequently (Eventually.of_forall fun _ ↦ gaussErr_ofReal
      (ofReal_mem_gammaAnalyticSet (by positivity))).frequently
theorem summable_gaussSeries (hs : ∀ m : ℕ, s ≠ -m) :
    Summable (fun n : ℕ ↦ 1 / (n + 1) - 1 / (s + n)) := summable_gaussTerm hs


theorem digamma_eq_gaussSeries (hs : ∀ m : ℕ, s ≠ -m) :
    digamma s = -Real.eulerMascheroniConstant + ∑' n : ℕ, (1 / (n + 1) - 1 / (s + n)) := by
  simpa [gaussErr, gaussSeries, gaussTerm, sub_eq_zero] using gaussErr_eq_zero (s := s) hs

end Complex

namespace X1Poly
open Real Set Filter MeasureTheory
open scoped Topology Interval
noncomputable section

def avg (g : ℝ → ℝ) : ℝ := (2 / π) * ∫ t in (0 : ℝ)..π / 2, g t

lemma avg_const (c : ℝ) : avg (fun _ => c) = c := by
  simp [avg]
  field_simp [Real.pi_ne_zero]

lemma avg_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun t => f t + g t) = avg f + avg g := by
  simp [avg, intervalIntegral.integral_add (hf.intervalIntegrable ..) (hg.intervalIntegrable ..),
    mul_add]

lemma avg_sub {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    avg (fun t => f t - g t) = avg f - avg g := by
  simp [avg, intervalIntegral.integral_sub (hf.intervalIntegrable ..) (hg.intervalIntegrable ..),
    mul_sub]

lemma avg_mul (c : ℝ) (f : ℝ → ℝ) :
    avg (fun t => c * f t) = c * avg f := by
  simp [avg, intervalIntegral.integral_const_mul]
  ring

lemma avg_cos_sq : avg (fun t => cos t ^ 2) = 1 / 2 := by
  simp [avg, integral_cos_sq]
  field_simp [Real.pi_ne_zero]

lemma trans_arc (g : ℝ → ℝ) :
    (∫ u in (0 : ℝ)..1, g u / sqrt (1 - u^2)) =
      ∫ t in (0 : ℝ)..π / 2, g (sin t) := by
  have hp : (0:ℝ) < π/2 := by positivity
  let f := fun u => g u / sqrt (1 - u^2)
  have H := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0:ℝ)) (b := π/2) (g := f) continuous_sin.continuousOn
    (fun t _ => hasDerivAt_sin t) (fun t ht => by
      simp only [min_eq_left hp.le, max_eq_right hp.le, mem_Ioo] at ht
      exact (cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩).le)
  rw [sin_zero, sin_pi_div_two] at H
  rw [← H]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [volume.ae_ne (π / 2 : ℝ)] with t hne ht
  rw [uIoc_of_le hp.le] at ht
  have hc := cos_pos_of_mem_Ioo (x := t) ⟨by linarith [ht.1], lt_of_le_of_ne ht.2 hne⟩
  simp only [Function.comp_apply, f, ← cos_sq']
  rw [sqrt_sq hc.le]
  field_simp

lemma trans_weight (g : ℝ → ℝ) :
    (∫ u in (0 : ℝ)..1, g u * sqrt (1 - u^2)) =
      ∫ t in (0 : ℝ)..π / 2, g (sin t) * cos t ^ 2 := by
  let f := fun u => g u * sqrt (1 - u^2)
  have hp : (0:ℝ) < π/2 := by positivity
  have H := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
    (a := (0:ℝ)) (b := π/2) (g := f) continuous_sin.continuousOn
    (fun t _ => hasDerivAt_sin t) (fun t ht => by
      simp only [min_eq_left hp.le, max_eq_right hp.le, mem_Ioo] at ht
      exact (cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩).le)
  rw [sin_zero, sin_pi_div_two] at H
  rw [← H]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hp.le] at ht
  have hc := cos_nonneg_of_mem_Icc (x := t) ⟨by linarith [ht.1], ht.2⟩
  simp only [Function.comp_apply, f, ← cos_sq', sqrt_sq hc]
  ring

def rad (a q : ℝ) := sqrt (a^2 + q^2)
def kern (a q t : ℝ) := a / (a^2 + q^2 * sin t ^ 2)

lemma rad_sq (a q : ℝ) : rad a q ^ 2 = a^2 + q^2 := by
  exact Real.sq_sqrt (by positivity)

lemma rad_ge {a q : ℝ} (_ha : 0 ≤ a) : a ≤ rad a q := by
  have h := rad_sq a q
  have : 0 ≤ rad a q := Real.sqrt_nonneg _
  nlinarith [sq_nonneg q]

lemma rad_pos {a : ℝ} (ha : 0 < a) (q : ℝ) : 0 < rad a q :=
  lt_of_lt_of_le ha (rad_ge ha.le)

lemma kern_cont {a : ℝ} (ha : 0 < a) (q : ℝ) : Continuous (kern a q) :=
  continuous_const.div (by fun_prop) (fun x => by positivity)

lemma angle_rat {a r q s c : ℝ} (ha : 0 < a) (hr : 0 < r)
    (hr2 : r^2 = a^2 + q^2) (hsc : s^2+c^2=1) :
    let N := (r-a)*s*c
    let D := a + (r-a)*s^2
    1 + (1 + (N / D)^2)⁻¹ *
        (((r-a)*(c^2-s^2)*D - N*(2*(r-a)*s*c))/D^2) =
      r * (a/(a^2+q^2*s^2)) := by
  dsimp only
  have hD : 0 < a+(r-a)*s^2 := by
    have : a ≤ r := by nlinarith [sq_nonneg q]
    positivity
  have hP : 0 < a^2+q^2*s^2 := by positivity
  have A : (a+(r-a)*s^2)^2+((r-a)*s*c)^2 = a^2+q^2*s^2 := by
    linear_combination ((r-a)^2*s^2)*hsc + s^2*hr2
  have B : a^2+q^2*s^2+(r-a)*(c^2-s^2)*(a+(r-a)*s^2)-
      (r-a)*s*c*(2*(r-a)*s*c) = r*a := by
    linear_combination (r-a)*(a-(r-a)*s^2)*hsc - s^2*hr2
  have I : 1 + ((r-a)*s*c/(a+(r-a)*s^2))^2 =
      (a^2+q^2*s^2)/(a+(r-a)*s^2)^2 := by
    field_simp
    linear_combination A
  rw [I, inv_div]
  field_simp
  linear_combination B

lemma avg_kern {a : ℝ} (ha : 0 < a) (q : ℝ) :
    avg (kern a q) = 1 / rad a q := by
  let r := rad a q
  have hr : 0 < r := rad_pos ha q
  have hra : a ≤ r := rad_ge ha.le
  let N := fun t => (r-a)*sin t*cos t
  let D := fun t => a+(r-a)*sin t^2
  let phi := fun t => t+arctan (N t / D t)
  have hh (t : ℝ) : HasDerivAt phi (r * kern a q t) t := by
    have hD : 0 < D t := by dsimp [D]; positivity
    have hn : HasDerivAt N ((r-a)*(cos t^2 - sin t^2)) t := by
      exact ((((hasDerivAt_sin t).const_mul (r-a)).mul (hasDerivAt_cos t))).congr_deriv
        (by ring)
    have hd : HasDerivAt D (2*(r-a)*sin t*cos t) t := by
      exact (((((hasDerivAt_sin t).pow 2).const_mul (r-a)).const_add a)).congr_deriv (by ring)
    have h := (hasDerivAt_id t).add ((hasDerivAt_arctan _).comp t (hn.div hd hD.ne'))
    exact h.congr_deriv (by
      simpa only [Pi.div_apply, one_div, N, D, kern] using
        (angle_rat ha hr (rad_sq a q) (sin_sq_add_cos_sq t)))
  have H := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (0:ℝ)) (b := π/2) (fun t _ => hh t)
    ((continuous_const.mul (kern_cont ha q)).intervalIntegrable ..)
  simp only [phi, N, D, sin_zero, sin_pi_div_two, cos_zero, cos_pi_div_two,
    mul_zero, zero_mul, zero_div, arctan_zero, add_zero, zero_add, sub_zero] at H
  rw [intervalIntegral.integral_const_mul] at H
  change 2 / π * _ = 1 / r
  field_simp [Real.pi_ne_zero, hr.ne']
  linarith

lemma avg_weight_kern {a : ℝ} (ha : 0 < a) (q : ℝ) :
    avg (fun t => kern a q t * cos t ^ 2) = 1 / (rad a q + a) := by
  have hr := rad_pos ha q
  by_cases hq : q = 0
  · subst q
    have H : kern a 0 = fun _ => 1 / a := by
      funext t
      simp [kern]; field_simp
    simp only [H, avg_mul, avg_cos_sq, rad, zero_pow two_ne_zero, add_zero, sqrt_sq ha.le]
    field_simp
    ring
  have Eq : (fun t => q^2 * (kern a q t * cos t ^ 2)) =
      (fun t => rad a q ^ 2 * kern a q t - a) := by
    funext t
    rw [rad_sq, kern]
    have hpos : 0 < a^2+q^2*sin t^2 := by positivity
    field_simp
    linear_combination q^2*(sin_sq_add_cos_sq t)
  have H := congrArg avg Eq
  rw [avg_mul, avg_sub (f := fun t => rad a q^2 * kern a q t) (g := fun _ => a)
      (continuous_const.mul (kern_cont ha q)) continuous_const,
    avg_mul, avg_kern ha q, avg_const] at H
  field_simp [hr.ne'] at H
  apply (eq_div_iff (by positivity : rad a q + a ≠ 0)).2
  have hh := rad_sq a q
  have hx : q^2 * (avg (fun t => kern a q t * cos t^2) * (rad a q + a) - 1)=0 := by
    have h' : q^2 * avg (fun t => kern a q t * cos t^2) = rad a q - a := by
      exact H
    linear_combination (rad a q+a)*h' + hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ hq))

end
end X1Poly

namespace X1Poly
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

def loss (a q : ℝ) := 1 / a - 1 / rad a q
def deficit (a q : ℝ) := (rad a q - a)^2 / rad a q
def lev (θ q : ℝ) := -(Complex.digamma (θ:ℂ)).re - ∑' j : ℕ, loss (θ+j) q
def defSum (θ q : ℝ) := ∑' j : ℕ, deficit (θ+j) q
def curv (θ q : ℝ) := ∑' j : ℕ, 1 / (rad (θ+j) q)^3

lemma rad_sub {a : ℝ} (ha : 0 < a) (q : ℝ) :
    rad a q - a = q^2 / (rad a q + a) := by
  apply (eq_div_iff (by positivity [rad_pos ha q])).2
  nlinarith [rad_sq a q]

lemma loss_bound {a : ℝ} (ha : 0 < a) (q : ℝ) :
    0 ≤ loss a q ∧ loss a q ≤ q^2 * (1/a^3) := by
  have hr := rad_pos ha q
  have hg := rad_ge (q := q) ha.le
  unfold loss
  constructor
  · exact sub_nonneg.mpr (one_div_le_one_div_of_le ha hg)
  · have H : 1/a - 1/rad a q = (rad a q - a)/(a*rad a q) := by field_simp
    rw [H, rad_sub ha, div_div]
    rw [mul_one_div]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (by nlinarith [mul_le_mul_of_nonneg_left hg (sq_nonneg a),
        mul_le_mul_of_nonneg_right hg (mul_nonneg ha.le hr.le)])

lemma deficit_bound {a : ℝ} (ha : 0 < a) (q : ℝ) :
    0 ≤ deficit a q ∧ deficit a q ≤ q^4 / (4*a^3) := by
  have hr := rad_pos ha q
  have hg := rad_ge (q := q) ha.le
  constructor
  · unfold deficit; positivity
  · rw [deficit, rad_sub ha, div_pow, ← pow_mul, div_div]
    norm_num
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    have h1 : (2*a)^2 ≤ (rad a q+a)^2 := by gcongr; linarith
    nlinarith [mul_le_mul_of_nonneg_right h1 hr.le,
      mul_le_mul_of_nonneg_left hg (sq_nonneg (2*a))]

lemma pos_shift (θ : ℝ) (hθ : 0 < θ) (j : ℕ) : 0 < θ + (j:ℝ) := by positivity

lemma sum_base {θ : ℝ} (hθ : 0 < θ) (p : ℕ) (hp : 1 < p) :
    Summable (fun j : ℕ => 1 / (θ+j)^p) := by
  apply Summable.of_norm_bounded_eventually_nat (Real.summable_one_div_nat_pow.mpr hp)
  filter_upwards [eventually_ge_atTop 1] with j hj
  rw [Real.norm_of_nonneg (by positivity)]
  exact one_div_le_one_div_of_le (by positivity : 0 < (j:ℝ)^p) (by gcongr; linarith)

lemma summable_loss {θ : ℝ} (hθ : 0 < θ) (q : ℝ) :
    Summable (fun j : ℕ => loss (θ+j) q) := by
  apply Summable.of_nonneg_of_le (fun j => (loss_bound (pos_shift _ hθ _) q).1)
    (fun j => (loss_bound (pos_shift _ hθ _) q).2) ((sum_base hθ 3 (by decide)).mul_left _)

lemma summable_deficit {θ : ℝ} (hθ : 0 < θ) (q : ℝ) :
    Summable (fun j : ℕ => deficit (θ+j) q) := by
  apply Summable.of_nonneg_of_le (fun j => (deficit_bound (pos_shift _ hθ _) q).1)
    (f := fun j : ℕ => (q^4/4)*(1/(θ+j)^3))
    (fun j => (deficit_bound (pos_shift _ hθ _) q).2.trans_eq (by field_simp)) ((sum_base hθ 3 (by decide)).mul_left _)

lemma summable_curv {θ : ℝ} (hθ : 0 < θ) (q : ℝ) :
    Summable (fun j : ℕ => 1/(rad (θ+j) q)^3) := by
  apply Summable.of_nonneg_of_le (f := fun j : ℕ => 1 / (θ+j)^3)
    (g := fun j : ℕ => 1/(rad (θ+j) q)^3) (fun j => by positivity [rad_pos (pos_shift _ hθ j) q])
    (fun j => one_div_le_one_div_of_le (by positivity : 0 < (θ+(j:ℝ))^3)
      (by gcongr; exact rad_ge (by positivity))) (sum_base hθ 3 (by decide))

lemma curv_pos {θ : ℝ} (hθ : 0 < θ) (q : ℝ) : 0 < curv θ q := by
  apply (summable_curv hθ q).tsum_pos (fun j => by positivity [rad_pos (pos_shift _ hθ j) q]) 0
  simp [rad_pos hθ q]

lemma rad_deriv {a : ℝ} (ha : 0 < a) (q : ℝ) :
    HasDerivAt (rad a) (q/rad a q) q := by
  have H := ((((hasDerivAt_id q).pow 2).const_add (a^2)).sqrt
    (by positivity : a^2+q^2 ≠ 0))
  exact H.congr_deriv (by simp [rad]; ring)

lemma loss_deriv {a : ℝ} (ha : 0 < a) (q : ℝ) :
    HasDerivAt (loss a) (q / (rad a q)^3) q := by
  have H := ((rad_deriv ha q).inv (rad_pos ha q).ne').const_sub (1/a)
  change HasDerivAt (fun y => 1/a - 1/rad a y) _ _
  simpa only [one_div, Pi.inv_apply] using H.congr_deriv (show -(-(q/rad a q) / (rad a q)^2) =
      q / (rad a q)^3 by ring)

lemma deficit_deriv {a : ℝ} (ha : 0 < a) (q : ℝ) :
    HasDerivAt (deficit a) (q^3 / (rad a q)^3) q := by
  have hr := rad_pos ha q
  have H := ((((rad_deriv ha q).sub_const a).pow 2).div (rad_deriv ha q) hr.ne')
  apply H.congr_deriv
  simp only [Pi.pow_apply]
  field_simp
  linear_combination q * rad_sq a q

lemma deriv_sums {θ : ℝ} (hθ : 0 < θ) (q : ℝ) :
    HasDerivAt (lev θ) (-q * curv θ q) q ∧
    HasDerivAt (defSum θ) (q^3 * curv θ q) q := by
  let B := |q|+1
  have hB : 0 < B := by dsimp [B]; positivity
  have hq : q ∈ Ioo (-B) B := ⟨by dsimp [B]; linarith [neg_abs_le q],
    by dsimp [B]; linarith [le_abs_self q]⟩
  have bound (n : ℕ) (y : ℝ) (hy : y ∈ Ioo (-B) B) (p : ℕ) :
      ‖y^p / (rad (θ+n) y)^3‖ ≤ B^p * (1/(θ+n)^3) := by
    have hra := rad_pos (pos_shift _ hθ n) y
    rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_nonneg (by positivity : 0 ≤ (rad (θ+n) y)^3),
      mul_one_div]
    apply div_le_div₀ (by positivity) (by gcongr; exact (abs_lt.mpr hy).le)
      (by positivity) (by gcongr; exact rad_ge (by positivity))
  have L := hasDerivAt_tsum_of_isPreconnected ((sum_base hθ 3 (by decide)).mul_left B)
    isOpen_Ioo (isPreconnected_Ioo (a := -B) (b := B))
    (g := fun (n : ℕ) y => loss (θ+n) y) (fun n y _ => loss_deriv (pos_shift _ hθ _) y)
    (fun n y hy => by simpa using bound n y hy 1) hq (summable_loss hθ q) hq
  have M := hasDerivAt_tsum_of_isPreconnected ((sum_base hθ 3 (by decide)).mul_left (B^3))
    isOpen_Ioo (isPreconnected_Ioo (a := -B) (b := B))
    (g := fun (n : ℕ) y => deficit (θ+n) y) (fun n y _ => deficit_deriv (pos_shift _ hθ _) y)
    (fun n y hy => bound n y hy 3) hq (summable_deficit hθ q) hq
  have scal (c : ℝ) : (∑' n : ℕ, c / (rad (θ+n) q)^3) = c * curv θ q := by
    simp only [curv, ← tsum_mul_left, mul_one_div]
  rw [scal] at L M
  refine ⟨?_, M⟩
  change HasDerivAt (fun y => -(Complex.digamma (θ:ℂ)).re - ∑' n : ℕ, loss (θ+n) y) _ _
  exact (L.const_sub _).congr_deriv (by ring)

lemma lev_zero {θ : ℝ} (hθ : 0 < θ) : lev θ 0 = -(Complex.digamma (θ:ℂ)).re := by
  have H (j : ℕ) : loss (θ+j) 0 = 0 := by simp [loss, rad, Real.sqrt_sq (pos_shift θ hθ j).le]
  simp [lev, H]

lemma lev_anti {θ : ℝ} (hθ : 0 < θ) : StrictAntiOn (lev θ) (Ici 0) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici 0) (fun q _ => (deriv_sums hθ q).1.continuousAt.continuousWithinAt)
  intro q hq
  rw [interior_Ici] at hq
  rw [(deriv_sums hθ q).1.deriv]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hq) (curv_pos hθ q)

end
end X1Poly

namespace X1Poly
open Real Set Filter MeasureTheory
open scoped Topology
open OMA.S_arxiv_2410_18818
noncomputable section

def psiR (θ u : ℝ) := (Complex.digamma ((θ:ℂ) + Complex.I * (u:ℂ))).re
lemma psi_zero (θ : ℝ) : psiR θ 0 = (Complex.digamma (θ:ℂ)).re := by simp [psiR]
lemma psi_reg {θ : ℝ} (hθ : 0 < θ) (u : ℝ) :
    (θ:ℂ)+Complex.I*(u:ℂ) ∈ Complex.gammaAnalyticSet := by
  intro m h
  have H := congrArg Complex.re h
  simp at H
  linarith [Nat.cast_nonneg (α := ℝ) m]
lemma psi_cont {θ : ℝ} (hθ : 0 < θ) : Continuous (psiR θ) := by
  apply continuous_iff_continuousAt.mpr
  intro u
  have hh := (Complex.differentiableOn_digamma.differentiableAt
    (Complex.isOpen_gammaAnalyticSet.mem_nhds (psi_reg hθ u))).continuousAt
  have H : ContinuousAt (fun y : ℝ => (θ:ℂ)+Complex.I*(y:ℂ)) u := by fun_prop
  have hc : ContinuousAt (Complex.digamma ∘ (fun y : ℝ => (θ:ℂ)+Complex.I*(y:ℂ))) u :=
    hh.comp_of_eq H rfl
  exact Complex.continuous_re.continuousAt.comp hc

lemma psi_has {θ : ℝ} (hθ : 0 < θ) (u : ℝ) : HasSum
    (fun n : ℕ => 1/(θ+n) - (θ+n)/((θ+n)^2+u^2)) (psiR θ u - psiR θ 0) := by
  let z := fun y : ℝ => (θ:ℂ)+Complex.I*(y:ℂ)
  have G (y : ℝ) : HasSum (fun n : ℕ => (1:ℂ)/(n+1)-1/(z y+n))
      (Complex.digamma (z y)+Real.eulerMascheroniConstant) := by
    rw [Complex.digamma_eq_gaussSeries (psi_reg hθ y)]
    simpa only [neg_add_cancel_comm] using (Complex.summable_gaussSeries (psi_reg hθ y)).hasSum
  have H := Complex.hasSum_re ((G u).sub (G 0))
  have H' : HasSum (fun n : ℕ =>
      (((1:ℂ)/(n+1)-1/(z u+n)) - (1/(n+1)-1/(z 0+n))).re) (psiR θ u-psiR θ 0) := by
    simpa only [add_sub_add_right_eq_sub, Complex.sub_re, z, psiR] using H
  apply H'.congr_fun
  intro n
  have hr := pos_shift _ hθ n
  rw [sub_sub_sub_cancel_left]
  simp [z, Complex.normSq_apply, sq, Complex.sub_re]

lemma kern_loss_bound {a : ℝ} (ha : 0 < a) (q t : ℝ) :
    0 ≤ 1/a-kern a q t ∧ 1/a-kern a q t ≤ q^2*(1/a^3) := by
  have hpos : 0 < a^2 + q^2*sin t^2 := by positivity
  have htr : sin t ^ 2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq t, sq_nonneg (cos t)]
  have H : 1/a-kern a q t = q^2*sin t^2/(a*(a^2+q^2*sin t^2)) := by
    unfold kern; field_simp; ring
  rw [H, mul_one_div]
  constructor
  · positivity
  · apply div_le_div₀ (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left htr (sq_nonneg q)])
      (by positivity) (by nlinarith [mul_nonneg ha.le (mul_nonneg (sq_nonneg q) (sq_nonneg (sin t)))])

lemma avg_hasSum {F : ℕ → ℝ → ℝ} {f : ℝ → ℝ} {B : ℕ → ℝ}
    (hF : ∀ n, Continuous (F n)) (hb : Summable B) (hbd : ∀ n t, ‖F n t‖ ≤ B n)
    (hs : ∀ t, HasSum (fun n => F n t) (f t)) : HasSum (fun n => avg (F n)) (avg f) := by
  exact (intervalIntegral.hasSum_integral_of_dominated_convergence (μ := volume)
    (a := 0) (b := π/2) (fun n _ => B n)
    (fun n => (hF n).aestronglyMeasurable) (fun n => Eventually.of_forall fun t _ => hbd n t)
    (Eventually.of_forall fun _ _ => hb) intervalIntegrable_const
    (Eventually.of_forall fun t _ => hs t)).mul_left (2/π)

lemma moments {θ : ℝ} (hθ : 0 < θ) (q : ℝ) :
    avg (fun t => psiR θ (q*sin t)) = - lev θ q ∧
    q^2*(2*avg (fun t => psiR θ (q*sin t)*cos t^2) - avg (fun t => psiR θ (q*sin t))) =
      - defSum θ q := by
  let f := fun t => psiR θ (q*sin t)
  let c := psiR θ 0
  let del := fun (n : ℕ) t => 1/(θ+n)-kern (θ+n) q t
  let B := fun n : ℕ => q^2*(1/(θ+n)^3)
  have hs (t : ℝ) : HasSum (fun n => del n t) (f t - c) := by
    simpa only [del, kern, f, c, mul_pow] using psi_has hθ (q*sin t)
  have hc (n : ℕ) : Continuous (del n) := continuous_const.sub (kern_cont (pos_shift _ hθ n) _)
  have hb := (sum_base hθ 3 (by decide)).mul_left (q^2)
  have hbd (n : ℕ) (t : ℝ) : ‖del n t‖ ≤ B n := by
    rw [Real.norm_of_nonneg (kern_loss_bound (pos_shift _ hθ n) q t).1]
    exact (kern_loss_bound (pos_shift _ hθ n) q t).2
  have hf : Continuous f := (psi_cont hθ).comp (continuous_const.mul continuous_sin)
  have hz : Continuous (fun t => cos t ^ 2) := continuous_cos.pow 2
  have A := avg_hasSum hc hb hbd hs
  have W := avg_hasSum (F := fun n t => del n t * cos t^2) (fun n => (hc n).mul hz) hb
    (fun n t => by
      rw [norm_mul]
      apply (mul_le_of_le_one_right (norm_nonneg _) _).trans (hbd n t)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [sin_sq_add_cos_sq t, sq_nonneg (sin t)])
    (fun t => (hs t).mul_right (cos t^2))
  have I (n : ℕ) : avg (del n) = loss (θ+n) q := by
    dsimp only [del, loss]
    rw [avg_sub continuous_const (kern_cont (pos_shift _ hθ n) q), avg_const, avg_kern (pos_shift _ hθ n)]
  have J (n : ℕ) : avg (fun t => del n t * cos t^2) = (1/(θ+n))/2 - 1/(rad (θ+n) q + (θ+n)) := by
    simp only [del, sub_mul]
    rw [avg_sub (f := fun t => (1/(θ+n))*cos t^2) (g := fun t => kern (θ+n) q t * cos t^2)
      (continuous_const.mul hz) ((kern_cont (pos_shift _ hθ n) _).mul hz), avg_mul, avg_cos_sq,
      avg_weight_kern (pos_shift _ hθ n)]
    ring
  simp only [I] at A
  simp only [J] at W
  rw [avg_sub hf continuous_const, avg_const] at A
  have wv : avg (fun t => (f t-c)*cos t^2) = avg (fun t => f t*cos t^2)-c/2 := by
    simp only [sub_mul]
    rw [avg_sub (f := fun t => f t*cos t^2) (g := fun t => c*cos t^2)
      (hf.mul hz) (continuous_const.mul hz), avg_mul, avg_cos_sq]; ring
  rw [wv] at W
  constructor
  · change avg f = -lev θ q
    rw [lev, A.tsum_eq]
    simp [c, psi_zero]
  · have T := ((W.mul_left 2).sub A).mul_left (q^2)
    have E (n : ℕ) : q^2 * (2*((1/(θ+n))/2-1/(rad (θ+n) q+(θ+n)))-loss (θ+n) q) =
        - deficit (θ+n) q := by
      let a : ℝ := θ+n
      have ha : 0 < a := pos_shift _ hθ n
      have hr := rad_pos ha q
      change q^2*(2*((1/a)/2-1/(rad a q+a))-loss a q) = - deficit a q
      unfold loss deficit
      rw [show 2*(1/a/2-1/(rad a q+a))-(1/a-1/rad a q) = 1/rad a q-2/(rad a q+a) by ring]
      have Hq : q^2 = (rad a q - a)*(rad a q+a) := by nlinarith [rad_sq a q]
      rw [Hq]
      field_simp
      ring
    have T' : HasSum (fun n : ℕ => -deficit (θ+n) q)
        (q^2*(2*(avg (fun t => f t*cos t^2)-c/2) - (avg f-c))) := T.congr_fun (fun n => (E n).symm)
    have hh := T'.tsum_eq
    rw [tsum_neg] at hh
    change q^2*(2*avg (fun t => f t*cos t^2) - avg f) = -(∑' j : ℕ, deficit (θ+j) q)
    linarith [hh]

lemma site_arc {θ : ℝ} (hθ : 0 < θ) (s b : ℝ) :
    (∫ u in (0:ℝ)..1, digammaTerm s θ b u / (π*sqrt (1-u^2))) =
      s - θ * lev θ (θ*b/2) := by
  let q := θ*b/2
  let g := fun u => (2*θ*psiR θ (q*u)+2*s)/π
  have E (u : ℝ) : digammaTerm s θ b u / (π*sqrt (1-u^2)) = g u / sqrt (1-u^2) := by
    have H : u*θ*b/2 = q*u := by dsimp [q]; ring
    simp only [digammaTerm, psiR, g, H]; ring
  simp_rw [E]
  rw [trans_arc]
  have hc : Continuous (fun t => psiR θ (q*sin t)) := (psi_cont hθ).comp (continuous_const.mul continuous_sin)
  have A := (moments hθ q).1
  unfold avg at A
  dsimp only [g]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
    (f := fun t => 2*θ*psiR θ (q*sin t)) (g := fun _ => 2*s)
    ((continuous_const.mul hc).intervalIntegrable ..) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  change _ = s - θ * lev θ q
  field_simp [Real.pi_ne_zero] at A ⊢
  linear_combination θ * A

lemma cutoff_at {θ : ℝ} (hθ : 0 < θ) {q : ℝ} (hq : 0 < q) :
    cutoff (θ*lev θ q) θ = 2*q/θ := by
  unfold cutoff
  have E : {b : ℝ | 0 < b ∧ (∫ u in (0:ℝ)..1, digammaTerm (θ*lev θ q) θ b u /
      (π*sqrt (1-u^2))) = 0} = {2*q/θ} := by
    ext b
    rw [Set.mem_ofPred_eq, site_arc hθ, mem_singleton_iff]
    constructor
    · rintro ⟨hb, he⟩
      have eq := (lev_anti hθ).injOn hq.le (show θ*b/2 ∈ Ici 0 from le_of_lt (by positivity : 0 < θ*b/2))
        (show lev θ q = lev θ (θ*b/2) by nlinarith [he])
      apply (eq_div_iff hθ.ne').2
      linarith
    · rintro rfl
      constructor
      · positivity
      · rw [show θ*(2*q/θ)/2=q by field_simp]; ring
  rw [E, csInf_singleton]

lemma integrand_at {θ : ℝ} (hθ : 0 < θ) {q : ℝ} (hq : 0 < q) :
    rateIntegrand (θ*lev θ q) θ = -defSum θ q/θ := by
  let s := θ*lev θ q
  let f := fun t => psiR θ (q*sin t)
  have hc : Continuous f := (psi_cont hθ).comp (continuous_const.mul continuous_sin)
  have hz : Continuous (fun t => cos t^2) := continuous_cos.pow 2
  rw [rateIntegrand, cutoff_at hθ hq]
  have E (u : ℝ) : digammaTerm (θ*lev θ q) θ (2*q/θ) u * sqrt (1-u^2)/(2*π) =
      ((2*θ*psiR θ (q*u)+2*s)/(2*π))*sqrt (1-u^2) := by
    have H : u*θ*(2*q/θ)/2 = q*u := by field_simp
    simp only [digammaTerm, s, psiR, H]; ring
  simp_rw [E]
  rw [trans_weight]
  have J (t : ℝ) : (2*θ*psiR θ (q*sin t)+2*s)/(2*π)*cos t^2 =
      (θ/π)*(f t*cos t^2)+(s/π)*cos t^2 := by dsimp [f]; ring
  simp_rw [J]
  rw [intervalIntegral.integral_add (f := fun t => (θ/π)*(f t*cos t^2))
    (g := fun t => (s/π)*cos t^2) ((continuous_const.mul (hc.mul hz)).intervalIntegrable ..)
    ((continuous_const.mul hz).intervalIntegrable ..), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul]
  obtain ⟨h1,h2⟩ := moments hθ q
  have h3 := avg_cos_sq
  change avg f = _ at h1
  change q^2*(2*avg (fun t => f t*cos t^2)-avg f)=_ at h2
  have iv (v : ℝ → ℝ) : (∫ t in (0:ℝ)..π/2, v t) = (π/2)*avg v := by
    unfold avg
    field_simp [Real.pi_ne_zero]
  rw [iv, iv (fun t => cos t^2), h3]
  dsimp only [s]
  field_simp [hθ.ne', Real.pi_ne_zero]
  linear_combination h2 + q^2*h1

end
end X1Poly

namespace X1Poly
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section

lemma tele (k : ℝ) (hk : 0 < k) (p : ℕ) (hp : p ≠ 0) : HasSum
    (fun n : ℕ => 1/(k+n)^p - 1/(k+n+1)^p) (1/k^p) := by
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => sub_nonneg.mpr
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith : k+(n:ℝ) ≤ k+n+1) p))) _).2
  let f := fun n : ℕ => 1/(k+n)^p
  have part (N : ℕ) : ∑ n ∈ Finset.range N, (1/(k+n)^p - 1/(k+n+1)^p) = f 0 - f N := by
    simpa [f, Nat.cast_succ, add_assoc] using (Finset.sum_range_sub' f N)
  simp_rw [part]
  have h : Tendsto (fun n : ℕ => 1/(k+n)) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds (tendsto_atTop_add_const_left atTop k tendsto_natCast_atTop_atTop)
  have h' : Tendsto f atTop (𝓝 0) := by simpa [f, div_pow, hp] using h.pow p
  simpa [f] using (tendsto_const_nhds (x := f 0)).sub h'

lemma tel1_bound {t : ℝ} (ht : 0 < t) :
    1/(t+1)^2 ≤ 1/t - 1/(t+1) := by
  field_simp
  nlinarith

lemma tel2_bound {t : ℝ} (ht : 0 < t) :
    2/(t+1)^3 ≤ 1/t^2 - 1/(t+1)^2 := by
  field_simp
  nlinarith [sq_nonneg t]

def shiftLoss (θ j : ℝ) := 1/j - 1/rad (θ+j) 2

lemma shift_has {θ : ℝ} (hθ : 0 < θ) :
    HasSum (fun n : ℕ => shiftLoss θ (n+1)) (eulerMascheroniConstant + 1/rad θ 2 - lev θ 2) := by
  have hreg (n : ℕ) : (θ : ℂ) ≠ -n := by exact_mod_cast ne_neg_natCast_of_pos hθ n
  have G : HasSum (fun n : ℕ => 1/(θ+n)-1/(n+1)) (-(Complex.digamma (θ:ℂ)).re - eulerMascheroniConstant) := by
    have H := Complex.hasSum_re (Complex.summable_gaussSeries hreg).hasSum.neg
    rw [Complex.digamma_eq_gaussSeries hreg]
    convert H using 1
    · funext n
      simp [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add,
        ← Complex.ofReal_div]
    · simp
  let h := fun n : ℕ => 1/rad (θ+n) 2 - 1/(n+1)
  have HH : HasSum h (lev θ 2 - eulerMascheroniConstant) := by
    have H : HasSum h (-(Complex.digamma (θ:ℂ)).re-eulerMascheroniConstant-
        ∑' j : ℕ, loss (θ+j) 2) :=
      (G.sub (summable_loss hθ 2).hasSum).congr_fun (fun n => by dsimp [h, loss]; ring)
    convert H using 0; unfold lev; ring
  have H' := (hasSum_nat_add_iff' (f := h) 1).2 HH
  have S := (tele 1 one_pos 1 one_ne_zero).sub H'
  have S' : HasSum (fun n : ℕ => shiftLoss θ (n+1))
      (1/1^1-(lev θ 2-eulerMascheroniConstant-∑ i ∈ Finset.range 1, h i)) :=
    S.congr_fun (fun n => by simp [shiftLoss, h, Nat.cast_add, add_comm, add_left_comm])
  have eq : 1/1^1-(lev θ 2-eulerMascheroniConstant-∑ i ∈ Finset.range 1, h i) =
      eulerMascheroniConstant+1/rad θ 2-lev θ 2 := by simp [h]; ring
  rw [eq] at S'
  exact S'

lemma shift_tail_bound {θ j : ℝ} (hθ : 0 < θ) (hj : 0 < j) :
    shiftLoss θ j ≤ θ/j^2+2/j^3 := by
  let a := θ+j
  have ha : 0 < a := by dsimp [a]; positivity
  have hr := rad_pos ha 2
  have hrg := rad_ge (q := (2:ℝ)) ha.le
  have hjr : j ≤ a := by dsimp [a]; linarith
  have e1 : 1/j-1/a = θ/(j*a) := by dsimp [a]; field_simp; ring
  have e2 : 1/a-1/rad a 2 = 4/((rad a 2+a)*(a*rad a 2)) := by
    rw [show 1/a-1/rad a 2 = (rad a 2-a)/(a*rad a 2) by field_simp, rad_sub ha, div_div]
    norm_num
  have h1 : θ/(j*a) ≤ θ/j^2 :=
    div_le_div_of_nonneg_left hθ.le (by positivity) (by nlinarith [mul_le_mul_of_nonneg_left hjr hj.le])
  have h2 : 4/((rad a 2+a)*(a*rad a 2)) ≤ 2/j^3 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have H : (2*j)*(j*j) ≤ (rad a 2+a)*(a*rad a 2) := by gcongr <;> linarith
    nlinarith
  unfold shiftLoss
  linarith [e1,e2,h1,h2]

lemma lev_two_pos {θ : ℝ} (hθ : 0 < θ) (hsmall : θ ≤ 1/100) : 0 < lev θ 2 := by
  have hs := shift_has hθ
  have B := ((tele 3 (by norm_num) 1 one_ne_zero).mul_left θ).add (tele 3 (by norm_num) 2 (by decide))
  have hs' := (summable_nat_add_iff (f := fun n : ℕ => shiftLoss θ (n+1)) 3).2 hs.summable
  have tail : (∑' n : ℕ, shiftLoss θ ((n+3:ℕ)+1)) ≤ θ/3+1/9 := by
    have H := hs'.tsum_le_tsum (fun n => ?_) B.summable
    · rw [B.tsum_eq] at H
      norm_num at H ⊢
      simpa only [mul_one_div] using H
    · push_cast
      let t := 3+(n:ℝ)
      have ht : 0 < t := by dsimp [t]; positivity
      have e : (n:ℝ)+3+1 = t+1 := by dsimp [t]; ring
      rw [e]
      have h := shift_tail_bound hθ (show 0 < t+1 by positivity)
      have h1 := mul_le_mul_of_nonneg_left (tel1_bound ht) hθ.le
      have h2 := tel2_bound ht
      norm_num only [pow_one]
      rw [mul_one_div] at h1
      exact h.trans (add_le_add h1 h2)
  have hpre := hs.summable.sum_add_tsum_nat_add 3
  rw [hs.tsum_eq] at hpre
  have hu (j r : ℝ) (hj : 0 ≤ j) (hr : 0 < r) (h : (1/100+j)^2+4 ≤ r^2) :
      rad (θ+j) 2 ≤ r := by
    have H : (θ+j)^2 ≤ (1/100+j)^2 := by gcongr
    nlinarith [rad_sq (θ+j) 2, Real.sqrt_nonneg ((θ+j)^2+2^2)]
  have d1 := one_div_le_one_div_of_le (rad_pos (show 0 < θ+1 by linarith) 2)
    (hu 1 (9/4) (by norm_num) (by norm_num) (by norm_num))
  have d2 := one_div_le_one_div_of_le (rad_pos (show 0 < θ+2 by linarith) 2)
    (hu 2 3 (by norm_num) (by norm_num) (by norm_num))
  have d3 := one_div_le_one_div_of_le (rad_pos (show 0 < θ+3 by linarith) 2)
    (hu 3 4 (by norm_num) (by norm_num) (by norm_num))
  have d0 := one_div_le_one_div_of_le (rad_pos hθ 2)
    (show rad θ 2 ≤ 21/10 from by simpa using hu 0 (21/10) (by norm_num) (by norm_num) (by norm_num))
  norm_num [Finset.sum_range_succ] at hpre tail
  have b1 : shiftLoss θ 1 ≤ 5/9 := by unfold shiftLoss; norm_num at d1 ⊢; linarith
  have b2 : shiftLoss θ 2 ≤ 1/6 := by unfold shiftLoss; norm_num at d2 ⊢; linarith
  have b3 : shiftLoss θ 3 ≤ 1/12 := by unfold shiftLoss; norm_num at d3 ⊢; linarith
  norm_num at d0
  linarith [Real.one_half_lt_eulerMascheroniConstant]

lemma deficit_two_bound {θ : ℝ} (hθ : 0 < θ) (hsmall : θ ≤ 1/100) :
    0 < 4 - defSum θ 2 - 2*θ := by
  let f := fun n : ℕ => deficit (θ+n) 2
  have hf : Summable f := summable_deficit hθ 2
  have hs' := (summable_nat_add_iff (f := f) 3).2 hf
  have B := (tele 2 (by norm_num) 2 (by decide)).mul_left 2
  have ht : (∑' n : ℕ, f (n+3)) ≤ 1/2 := by
    have H := hs'.tsum_le_tsum (fun n => ?_) B.summable
    · rw [B.tsum_eq] at H
      norm_num at H ⊢
      exact H
    · let t := 2+(n:ℝ)
      have Ht : 0 < t := by dsimp [t]; positivity
      have hj : 0 < θ+((n+3:ℕ):ℝ) := by positivity
      have h := (deficit_bound hj 2).2
      change deficit (θ+((n+3:ℕ):ℝ)) 2 ≤ _
      refine h.trans ?_
      have he : θ+((n+3:ℕ):ℝ) = θ+(t+1) := by dsimp [t]; push_cast; ring
      rw [he, show (2:ℝ)^4/(4*(θ+(t+1))^3) = 4/(θ+(t+1))^3 by rw [div_mul_eq_div_div]; norm_num]
      have hh : 4/(θ+(t+1))^3 ≤ 4/(t+1)^3 :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith : t+1 ≤ θ+(t+1)) 3)
      refine hh.trans ?_
      have hb := tel2_bound Ht
      change 4/(t+1)^3 ≤ 2*(1/t^2-1/(t+1)^2)
      calc
        4/(t+1)^3 = 2*(2/(t+1)^3) := by ring
        _ ≤ _ := by linarith
  have d0 : deficit θ 2 ≤ 2 := by
    have ha := rad_pos hθ 2
    have hg := rad_ge (q:= (2:ℝ)) hθ.le
    have hq : rad θ 2 - θ ≤ 2 := by nlinarith [rad_sq θ 2]
    rw [deficit, div_le_iff₀ ha]
    nlinarith [mul_le_mul_of_nonneg_left hq (sub_nonneg.mpr hg)]
  have d1 : deficit (θ+1) 2 ≤ 8/9 := by
    let a := θ+1
    have ha : 0 < a := by dsimp [a]; positivity
    have hR : 2 ≤ rad a 2 := by nlinarith [rad_sq a 2, rad_pos ha 2, sq_nonneg a]
    change deficit a 2 ≤ 8/9
    rw [deficit, rad_sub ha, div_pow, div_div]
    apply (div_le_iff₀ (by positivity [rad_pos ha 2])).2
    have hg : (3:ℝ)^2 * 2 ≤ (rad a 2+a)^2*rad a 2 := by
      gcongr; dsimp [a] at *; linarith
    nlinarith
  have d2 : deficit (θ+2) 2 ≤ 1/2 := by
    refine (deficit_bound (show 0 < θ+2 by positivity) 2).2.trans ?_
    apply (div_le_iff₀ (by positivity)).2
    have H : (2:ℝ)^3 ≤ (θ+2)^3 := by gcongr; linarith
    linarith
  have he := hf.sum_add_tsum_nat_add 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, f, Nat.cast_zero,
    Nat.cast_one, Nat.cast_ofNat, add_zero] at he
  change 0 < 4 - ∑' n : ℕ, deficit (θ+n) 2 - 2*θ
  linarith

end
end X1Poly

namespace X1Poly
open MeasureTheory Filter Set Real
open scoped BigOperators ENNReal Topology
open OMA.S_arxiv_2410_18818
noncomputable section

def baseDensity (a w : ℝ) : ℝ :=
  if 0 < w then w ^ (-a-1) / Real.Gamma a else 0

def dens (a x w : ℝ) : ℝ := baseDensity a w * exp (-(x / w))

lemma dens_nonneg {a : ℝ} (ha : 0 < a) (x w : ℝ) : 0 ≤ dens a x w := by
  unfold dens baseDensity
  split_ifs with h
  · positivity
  · simp

lemma dens_pos {a w : ℝ} (ha : 0 < a) (hw : 0 < w) (x : ℝ) : 0 < dens a x w := by
  simp only [dens, baseDensity, if_pos hw]
  positivity

lemma dens_meas (a x : ℝ) : Measurable (dens a x) := by
  unfold dens baseDensity
  exact (Measurable.ite measurableSet_Ioi (by fun_prop) measurable_const).mul (by fun_prop)

lemma dens_scale {c : ℝ} (hc : 0 < c) (a x w : ℝ) :
    dens a (c*x) (c*w) = c ^ (-a-1) * dens a x w := by
  unfold dens baseDensity
  simp only [mul_pos_iff_of_pos_left hc, mul_div_mul_left _ _ hc.ne']
  split_ifs with hw
  · rw [Real.mul_rpow hc.le hw.le]; ring
  · ring

lemma dens_int_one {a : ℝ} (ha : 0 < a) : Integrable (dens a 1) := by
  have G := Real.GammaIntegral_convergent ha
  let g := fun x : ℝ => exp (-x) * x^(a-1)
  have hG : IntegrableOn g (Ioi 0) := G
  have H := (integrableOn_Ioi_comp_rpow_iff g (p := -1) (by norm_num)).2 hG
  have hI : IntegrableOn (dens a 1) (Ioi 0) := by
    apply (H.div_const (Real.Gamma a)).congr
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with w hw
    have hw' : 0 < w := hw
    simp only [dens, baseDensity, if_pos hw', g, smul_eq_mul,
      abs_neg, abs_one, one_mul, Real.rpow_neg_one, one_div]
    rw [Real.inv_rpow hw'.le, ← Real.rpow_neg hw'.le]
    rw [show - (1:ℝ) - 1 = -2 by ring]
    rw [show -a-1 = (-2:ℝ) + -(a-1) by ring, Real.rpow_add hw']
    ring
  rw [← integrable_indicator_iff measurableSet_Ioi] at hI
  apply hI.congr
  filter_upwards with w
  by_cases hw : 0 < w
  · simp [Set.indicator, hw]
  · simp [Set.indicator, hw, dens, baseDensity]

lemma law_dens (θ : ℝ) : weightLaw θ = volume.withDensity (fun w => ENNReal.ofReal (dens (2*θ) 1 w)) := by
  unfold weightLaw
  congr 1
  funext w
  simp only [dens, baseDensity, neg_mul, neg_div]
  split_ifs with hw
  · congr 1
    change w ^ (-(2*θ)-1) * exp (-(1/w)) / _ = w ^ (-(2*θ)-1) / _ * exp (-(1/w))
    ring
  · simp

lemma finite_law {θ : ℝ} (hθ : 0 < θ) : IsFiniteMeasure (weightLaw θ) := by
  rw [law_dens]
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (dens_int_one (by positivity))
    (Eventually.of_forall (dens_nonneg (by positivity) 1))]
  exact ENNReal.ofReal_ne_top

lemma pi_density {ι : Type*} [Fintype ι] {θ : ℝ} (hθ : 0 < θ) :
    Measure.pi (fun _ : ι => weightLaw θ) =
      volume.withDensity (fun w : ι → ℝ => ENNReal.ofReal (∏ i, dens (2*θ) 1 (w i))) := by
  let := finite_law hθ
  have ha : 0 < 2*θ := by positivity
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  change (∫⁻ w in Set.univ.pi s, _ ∂(Measure.pi fun _ : ι => (volume : Measure ℝ))) = _
  rw [Measure.restrict_pi_pi]
  have hi (i : ι) : Integrable (dens (2*θ) 1) (volume.restrict (s i)) :=
    (dens_int_one ha).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod hi) (Eventually.of_forall
    fun w => Finset.prod_nonneg fun i _ => dens_nonneg ha _ _)]
  rw [integral_fintype_prod_eq_prod]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (dens_nonneg ha 1))]
  apply Finset.prod_congr rfl
  intro i _
  rw [law_dens, withDensity_apply _ (hs i), ofReal_integral_eq_lintegral_ofReal (hi i)
    (Eventually.of_forall (dens_nonneg ha 1))]

lemma poly_cont (d : ℕ) : Continuous (partitionFunction (d := d)) := by
  classical
  unfold partitionFunction
  fun_prop

lemma poly_zero (d : ℕ) : partitionFunction (d := d) 0 = 0 := by
  classical
  simp [partitionFunction]

lemma poly_smul (d : ℕ) (c : ℝ) (w : Site d → ℝ) :
    partitionFunction (c • w) = c^(2*d+1) * partitionFunction w := by
  classical
  simp [partitionFunction, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.mul_sum]

def sampleSet (d : ℕ) : Set (Site d → ℝ) := {w | |partitionFunction w| ≤ 1}
lemma sampleSet_meas (d : ℕ) : MeasurableSet (sampleSet d) :=
  measurableSet_le (poly_cont d).abs.measurable measurable_const

def joint (d : ℕ) (a x : ℝ) (w : Site d → ℝ) := ∏ i, dens a x (w i)
def mass (d : ℕ) (a x : ℝ) := ∫ w in sampleSet d, joint d a x w
lemma joint_meas (d : ℕ) (a x : ℝ) : Measurable (joint d a x) := by
  unfold joint
  exact Finset.measurable_prod _ fun i _ => (dens_meas a x).comp (measurable_pi_apply _)
lemma joint_nonneg (d : ℕ) {a : ℝ} (ha : 0 < a) (x : ℝ) (w : Site d → ℝ) :
    0 ≤ joint d a x w := Finset.prod_nonneg fun _i _ => dens_nonneg ha _ _
lemma joint_int_one (d : ℕ) {a : ℝ} (ha : 0 < a) : Integrable (joint d a 1) :=
  Integrable.fintype_prod (fun _ => dens_int_one ha)

lemma joint_scale (d : ℕ) {c : ℝ} (hc : 0 < c) (a x : ℝ) (w : Site d → ℝ) :
    joint d a (c*x) (c • w) = (c^(-a-1))^((d+1)^2) * joint d a x w := by
  unfold joint
  simp [Pi.smul_apply, smul_eq_mul, dens_scale hc, Finset.prod_mul_distrib,
    Site, Fintype.card_prod, sq]

end
end X1Poly

namespace X1Poly
open MeasureTheory Filter Set Real
open scoped BigOperators ENNReal Topology
open OMA.S_arxiv_2410_18818
noncomputable section

lemma joint_int (d : ℕ) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : Integrable (joint d a x) := by
  apply (integrable_comp_smul_iff volume _ hx.ne').1
  apply ((joint_int_one d ha).const_mul ((x^(-a-1))^((d+1)^2))).congr
  filter_upwards with w
  simpa using (joint_scale d hx a 1 w).symm

lemma mass_pos (d : ℕ) {a x : ℝ} (ha : 0 < a) (hx : 0 < x) : 0 < mass d a x := by
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (joint_nonneg d ha x))
    (joint_int d ha hx).integrableOn).2
  have h0 : ∀ᶠ w : Site d → ℝ in 𝓝 0, |partitionFunction w| < 1 :=
    (poly_cont d).abs.continuousAt.eventually_lt continuousAt_const (by simp [poly_zero])
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp h0
  let U : Set (Site d → ℝ) := Set.univ.pi (fun _ => Ioo 0 r)
  have hU : 0 < (volume : Measure (Site d → ℝ)) U := by
    change 0 < (Measure.pi fun _ : Site d => (volume : Measure ℝ)) _
    rw [Measure.pi_pi]
    apply pos_iff_ne_zero.mpr
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by simp [Real.volume_Ioo, hr]
  refine hU.trans_le (measure_mono ?_)
  intro w hw
  have hw' (i : Site d) : w i ∈ Ioo 0 r := hw i (mem_univ _)
  refine ⟨?_, le_of_lt (hball ?_)⟩
  · exact (Finset.prod_pos fun i _ => dens_pos ha (hw' i).1 x).ne'
  · change w ∈ Metric.ball (0 : Site d → ℝ) r
    rw [ball_pi _ hr]
    exact fun i _ => by simpa [Real.dist_eq, abs_of_pos (hw' i).1] using (hw' i).2

lemma joint_fact (d : ℕ) (a x : ℝ) (w : Site d → ℝ) :
    joint d a x w = (∏ i, baseDensity a (w i)) * exp (x * ∑ i, -(1 / w i)) := by
  simp only [joint, dens, Finset.prod_mul_distrib, ← Real.exp_sum]
  congr 2
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma joint_interp (d : ℕ) {a p b : ℝ} (ha : 0 < a) (hp : 0 < p) (hb : 0 < b)
    (hs : p+b=1) (x y : ℝ) (w : Site d → ℝ) :
    joint d a (p*x+b*y) w = (joint d a x w)^p * (joint d a y w)^b := by
  simp only [joint_fact]
  let C := ∏ i, baseDensity a (w i)
  let z := ∑ i, -(1 / w i)
  have hC : 0 ≤ C := Finset.prod_nonneg fun i _ => by
    unfold baseDensity
    split_ifs with h <;> positivity
  change C * exp ((p*x+b*y)*z) = (C*exp (x*z))^p*(C*exp (y*z))^b
  rcases hC.eq_or_lt with hc | hc
  · simp [← hc, Real.zero_rpow hp.ne', Real.zero_rpow hb.ne']
  rw [Real.mul_rpow hc.le (exp_pos _).le, Real.mul_rpow hc.le (exp_pos _).le,
    ← Real.exp_mul, ← Real.exp_mul]
  calc
    _ = C^(p+b) * exp ((x*z)*p + (y*z)*b) := by rw [hs, Real.rpow_one]; congr 2; ring
    _ = _ := by rw [Real.rpow_add hc, Real.exp_add]; ring

lemma logmass_convex (d : ℕ) {a : ℝ} (ha : 0 < a) :
    ConvexOn ℝ (Ioi 0) (fun x => log (mass d a x)) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy p b hp hb hs
  rcases hp.eq_or_lt with rfl | hp
  · simp_all
  rcases hb.eq_or_lt with rfl | hb
  · simp_all
  have hx' : 0 < x := hx
  have hy' : 0 < y := hy
  let X := mass d a x
  let Y := mass d a y
  have hX : 0 < X := mass_pos d ha hx'
  have hY : 0 < Y := mass_pos d ha hy'
  have hz : 0 < p*x+b*y := by positivity
  have hK : 0 < X^p * Y^b := by positivity
  have hpt (w : Site d → ℝ) :
      joint d a (p*x+b*y) w / (X^p * Y^b) ≤
        (p/X) * joint d a x w + (b/Y) * joint d a y w := by
    have HH := Real.geom_mean_le_arith_mean2_weighted hp.le hb.le
      (div_nonneg (joint_nonneg d ha x w) hX.le) (div_nonneg (joint_nonneg d ha y w) hY.le) hs
    rw [Real.div_rpow (joint_nonneg d ha x w) hX.le,
      Real.div_rpow (joint_nonneg d ha y w) hY.le] at HH
    rw [joint_interp d ha hp hb hs]
    convert HH using 1 <;> ring
  let μ := (volume : Measure (Site d → ℝ)).restrict (sampleSet d)
  have H := integral_mono (μ := μ) ((joint_int d ha hz).integrableOn.div_const (X^p*Y^b))
    (((joint_int d ha hx').integrableOn.const_mul (p/X)).add
      ((joint_int d ha hy').integrableOn.const_mul (b/Y))) hpt
  simp only [Pi.add_apply] at H
  dsimp only [μ] at H
  rw [integral_div, integral_add ((joint_int d ha hx').integrableOn.const_mul _)
    ((joint_int d ha hy').integrableOn.const_mul _), integral_const_mul, integral_const_mul] at H
  change mass d a (p*x+b*y) / (X^p*Y^b) ≤ p/X*X+b/Y*Y at H
  rw [div_mul_cancel₀ _ hX.ne', div_mul_cancel₀ _ hY.ne', hs, div_le_one hK] at H
  have Hl := Real.log_le_log (mass_pos d ha hz) H
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hX, Real.log_rpow hY] at Hl
  exact Hl

def finiteLevel (d : ℕ) (θ x : ℝ) :=
  -((2*d+1 : ℕ):ℝ) / (2*((d:ℝ)+1)) * θ * log x

lemma normalized_scale (d : ℕ) {θ x : ℝ} (hθ : 0 < θ) (hx : 0 < x) (hx1 : x < 1) :
    normalizedLogTail d (finiteLevel d θ x) θ + 2*θ*log x =
      -log (mass d (2*θ) x) / ((d:ℝ)+1)^2 := by
  let a := 2*θ
  let N := (d+1)^2
  let l := 2*d+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hN : (N:ℝ) = ((d:ℝ)+1)^2 := by dsimp [N]; push_cast; ring
  have hcut : 2*((d:ℝ)+1)*finiteLevel d θ x / θ = -(l:ℝ)*log x := by
    unfold finiteLevel l
    field_simp
  have heq : {w : Site d → ℝ | log (partitionFunction w) ≤ -(l:ℝ)*log x} =
      (fun w : Site d → ℝ => x • w) ⁻¹' sampleSet d := by
    ext w
    change log (partitionFunction w) ≤ -(l:ℝ)*log x ↔ |partitionFunction (x • w)| ≤ 1
    rw [poly_smul, abs_mul, abs_of_pos (pow_pos hx _)]
    have hl : x^l>0 := pow_pos hx _
    rw [← Real.log_abs]
    by_cases h : |partitionFunction w| = 0
    · simp only [h, mul_zero, zero_le_one, Real.log_zero, iff_true]
      exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Nat.cast_nonneg _)) (Real.log_nonpos hx.le hx1.le)
    rw [← (Real.log_le_log_iff (mul_pos hl (lt_of_le_of_ne (abs_nonneg _) (Ne.symm h)))
      zero_lt_one), Real.log_one, Real.log_mul hl.ne' h, Real.log_pow]
    constructor <;> intro hh <;> linarith
  let A := (fun w : Site d → ℝ => x • w) ⁻¹' sampleSet d
  have hmA : MeasurableSet A := (sampleSet_meas d).preimage (by fun_prop)
  have pr : ((Measure.pi fun _ : Site d => weightLaw θ) A).toReal =
      ∫ w in A, joint d a 1 w := by
    rw [pi_density hθ, withDensity_apply _ hmA]
    change (∫⁻ w in A, ENNReal.ofReal (joint d a 1 w)).toReal = _
    rw [← ofReal_integral_eq_lintegral_ofReal (joint_int_one d ha).integrableOn
        (Eventually.of_forall (joint_nonneg d ha 1)), ENNReal.toReal_ofReal]
    exact integral_nonneg (joint_nonneg d ha 1)
  let k := (x^(-a-1))^N
  have hk : 0 < k := by dsimp [k]; positivity
  have re (w : Site d → ℝ) :
      (sampleSet d).indicator (joint d a x) (x • w) = k * A.indicator (joint d a 1) w := by
    by_cases hw : w ∈ A
    · rw [Set.indicator_of_mem hw, Set.indicator_of_mem (show x • w ∈ sampleSet d from hw)]
      simpa [k,N] using joint_scale d hx a 1 w
    · rw [Set.indicator_of_notMem hw, Set.indicator_of_notMem (show x • w ∉ sampleSet d from hw)]
      ring
  have Hi := Measure.integral_comp_smul_of_nonneg (volume : Measure (Site d → ℝ))
    ((sampleSet d).indicator (joint d a x)) x (hR := hx.le)
  simp_rw [re] at Hi
  rw [integral_const_mul, integral_indicator hmA, integral_indicator (sampleSet_meas d)] at Hi
  have hdim : Module.finrank ℝ (Site d → ℝ) = N := by simp [Site, N, sq]
  rw [hdim, smul_eq_mul] at Hi
  change k * (∫ w in A, joint d a 1 w) = (x^N)⁻¹ * mass d a x at Hi
  have hmass := mass_pos d ha hx
  have hpr : 0 < ∫ w in A, joint d a 1 w := by
    have hh : 0 < k*(∫ w in A, joint d a 1 w) := Hi ▸ (by positivity)
    exact pos_of_mul_pos_right hh hk.le
  have H := congrArg Real.log Hi
  rw [Real.log_mul hk.ne' hpr.ne', Real.log_mul (by positivity) hmass.ne', Real.log_inv,
    Real.log_pow] at H
  simp only [Real.log_pow, Real.log_rpow hx] at H
  unfold normalizedLogTail
  dsimp only
  rw [hcut, heq, pr]
  rw [hN] at H
  dsimp [a] at H ⊢
  field_simp
  linarith

end
end X1Poly

namespace X1Poly
open Real Filter MeasureTheory Set Topology
open scoped Topology
open OMA.S_arxiv_2410_18818
noncomputable section

def level (θ q : ℝ) := θ*lev θ q
def wall (θ q : ℝ) := exp (-lev θ q)
def xRange (θ : ℝ) := Ioo (wall θ 0) (min 1 (wall θ 3))
def corrected (θ x : ℝ) := rateFunction (-θ*log x) θ + 2*θ*log x

lemma level_cont {θ : ℝ} (hθ : 0 < θ) : Continuous (level θ) := by
  refine continuous_const.mul (continuous_iff_continuousAt.mpr (fun q => (deriv_sums hθ q).1.continuousAt))

lemma level_anti {θ : ℝ} (hθ : 0 < θ) : StrictAntiOn (level θ) (Ici 0) :=
  fun _x hx _y hy hxy => mul_lt_mul_of_pos_left (lev_anti hθ hx hy hxy) hθ

lemma top_level {θ : ℝ} (hθ : 0 < θ) : level θ 0 = typicalLevel θ := by
  simp [level, lev_zero hθ, typicalLevel]

lemma zero_endpoint {θ : ℝ} (hθ : 0 < θ) : cutoff (level θ 0) θ = 0 := by
  have he : {b : ℝ | 0 < b ∧ (∫ u in (0:ℝ)..1, digammaTerm (level θ 0) θ b u /
      (π*sqrt (1-u^2))) = 0} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro b hb
    obtain ⟨hb, h⟩ := hb
    rw [site_arc hθ] at h
    have hq : 0 < θ*b/2 := by positivity
    have hh := level_anti hθ (show (0:ℝ) ∈ Ici 0 by simp) hq.le hq
    change θ*lev θ (θ*b/2) < level θ 0 at hh
    linarith
  simp [cutoff, he]

lemma integrand_all {θ q : ℝ} (hθ : 0 < θ) (hq : 0 ≤ q) :
    rateIntegrand (level θ q) θ = -defSum θ q / θ := by
  rcases hq.eq_or_lt with rfl | hp
  · have z (n : ℕ) : deficit (θ+n) 0 = 0 := by simp [deficit, rad, sqrt_sq (pos_shift _ hθ n).le]
    simp [rateIntegrand, zero_endpoint hθ, defSum, z]
  · exact integrand_at hθ hp

lemma integral_factor_cont {θ : ℝ} (hθ : 0 < θ) :
    ContinuousOn (fun s => rateIntegrand s θ) (Icc (level θ 3) (level θ 0)) := by
  let S := Icc (0:ℝ) 3
  let T := Icc (level θ 3) (level θ 0)
  have hi : level θ '' S = T :=
    (level_cont hθ).continuousOn.image_Icc_of_antitoneOn (by norm_num : (0:ℝ) ≤ 3)
    ((level_anti hθ).antitoneOn.mono fun q hq => hq.1)
  let f : S → T := fun q => ⟨level θ q, hi ▸ Set.mem_image_of_mem _ q.2⟩
  have fc : Continuous f := ((level_cont hθ).comp continuous_subtype_val).subtype_mk _
  have fs : Function.Surjective f := by
    intro s
    have him : (s:ℝ) ∈ level θ '' S := hi.symm ▸ (show (s:ℝ) ∈ T from s.2)
    obtain ⟨q,hq,h⟩ := him
    exact ⟨⟨q,hq⟩, Subtype.ext h⟩
  have Q := IsQuotientMap.of_surjective_continuous fs fc
  rw [continuousOn_iff_continuous_domRestrict]
  apply Q.continuous_iff.mpr
  have H : Continuous (fun q : ℝ => -defSum θ q / θ) :=
    ((continuous_iff_continuousAt.mpr fun q => (deriv_sums hθ q).2.continuousAt).neg).div_const θ
  exact (H.comp continuous_subtype_val).congr (fun q => (integrand_all hθ q.2.1).symm)

lemma rate_d {θ s : ℝ} (hθ : 0 < θ) (hs : s ∈ Ioo (level θ 3) (level θ 0)) :
    HasDerivAt (fun u => rateFunction u θ) (rateIntegrand s θ) s := by
  have hc := integral_factor_cont hθ
  have hm := Icc_mem_nhds hs.1 hs.2
  have hlocal := hc.continuousAt hm
  have hmss : StronglyMeasurableAtFilter (fun t => rateIntegrand t θ) (𝓝 s) :=
    ⟨_, hm, hc.aestronglyMeasurable measurableSet_Icc⟩
  have hi : IntervalIntegrable (fun t => rateIntegrand t θ) volume s (level θ 0) :=
    (hc.mono (Icc_subset_Icc_left hs.1.le)).intervalIntegrable_of_Icc hs.2.le
  have H := (intervalIntegral.integral_hasDerivAt_left hi hmss hlocal).neg
  rw [top_level hθ, neg_neg] at H
  exact H

lemma range_info {θ x : ℝ} (hθ : 0 < θ) (hx : x ∈ xRange θ) :
    0 < x ∧ x < 1 ∧ 0 < -θ*log x ∧ -θ*log x ∈ Ioo (level θ 3) (level θ 0) := by
  have h0 := lt_trans (exp_pos _) hx.1
  have h1 := lt_of_lt_of_le hx.2 (min_le_left _ _)
  have h3 := lt_of_lt_of_le hx.2 (min_le_right _ _)
  have hL := Real.log_lt_log (exp_pos _) hx.1
  have hR := Real.log_lt_log h0 h3
  simp only [wall, Real.log_exp] at hL hR
  exact ⟨h0,h1,mul_pos_of_neg_of_neg (neg_lt_zero.mpr hθ) (Real.log_neg h0 h1),
    by dsimp [level]; nlinarith [mul_lt_mul_of_pos_left hR hθ],
    by dsimp [level]; nlinarith [mul_lt_mul_of_pos_left hL hθ]⟩

lemma corrected_d {θ x : ℝ} (hθ : 0 < θ) (hx : x ∈ xRange θ) :
    HasDerivAt (corrected θ) ((2*θ-θ*rateIntegrand (-θ*log x) θ)/x) x := by
  obtain ⟨hx0,_,_,hs⟩ := range_info hθ hx
  have L := Real.hasDerivAt_log hx0.ne'
  have H := ((rate_d hθ hs).comp x (L.const_mul (-θ))).add (L.const_mul (2*θ))
  apply H.congr_deriv
  ring

lemma range_at {θ q : ℝ} (hθ : 0 < θ) (hq : 0 < q) (hq3 : q < 3) (hl : 0 < lev θ q) :
    wall θ q ∈ xRange θ := by
  have m := lev_anti hθ
  exact ⟨exp_lt_exp.mpr (neg_lt_neg (m (by simp) hq.le hq)),
    lt_min (exp_lt_one_iff.mpr (neg_lt_zero.mpr hl))
      (exp_lt_exp.mpr (neg_lt_neg (m hq.le (by norm_num) hq3)))⟩

lemma deriv_at_wall {θ q : ℝ} (hθ : 0 < θ) (hq : 0 < q) (hx : wall θ q ∈ xRange θ) :
    deriv (corrected θ) (wall θ q) = (2*θ+defSum θ q)*exp (lev θ q) := by
  rw [(corrected_d hθ hx).deriv]
  simp only [wall, Real.log_exp, neg_mul_neg]
  rw [integrand_at hθ hq, Real.exp_neg]
  field_simp
  ring

def Approx (θ : ℝ) := ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ d ≥ N,
  ∀ s : ℝ, ε < s → s < typicalLevel θ → |normalizedLogTail d s θ - rateFunction s θ| < δ

lemma finiteLevel_limit (θ : ℝ) (x : ℝ) : Tendsto (fun d => finiteLevel d θ x) atTop (𝓝 (-θ*log x)) := by
  have H : Tendsto (fun d : ℕ => θ*log x/2 / ((d:ℝ)+1)) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  have HH := H.const_add (-θ*log x)
  rw [add_zero] at HH
  refine HH.congr fun d => ?_
  dsimp [finiteLevel]
  push_cast
  field_simp
  ring

lemma approx_limit {θ x : ℝ} (hθ : 0 < θ) (A : Approx θ) (hx : x ∈ xRange θ) :
    Tendsto (fun d => normalizedLogTail d (finiteLevel d θ x) θ + 2*θ*log x)
      atTop (𝓝 (corrected θ x)) := by
  obtain ⟨_,_,hs,hr⟩ := range_info hθ hx
  let s := -θ*log x
  have htop : s < typicalLevel θ := top_level hθ ▸ hr.2
  have H := finiteLevel_limit θ x
  have D : Tendsto (fun d => normalizedLogTail d (finiteLevel d θ x) θ - rateFunction (finiteLevel d θ x) θ)
      atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    obtain ⟨N, h⟩ := A (s/2) (by dsimp [s]; positivity) δ hδ
    filter_upwards [eventually_ge_atTop N, H.eventually_const_lt (show s/2 < s by dsimp [s]; linarith),
      H.eventually_lt_const htop] with d hd h1 h2
    simpa only [Real.dist_eq, sub_zero] using h d hd _ h1 h2
  have R := (rate_d hθ hr).continuousAt.tendsto.comp H
  have Res := (D.add R).add_const (2*θ*log x)
  simpa only [Function.comp_def, sub_add_cancel, zero_add, corrected] using Res

lemma corrected_concave {θ : ℝ} (hθ : 0 < θ) (A : Approx θ) : ConcaveOn ℝ (xRange θ) (corrected θ) := by
  have hJ : Convex ℝ (xRange θ) := convex_Ioo _ _
  refine ⟨hJ, ?_⟩
  intro x hx y hy p b hp hb hs
  let z := p*x+b*y
  have hz : z ∈ xRange θ := hJ hx hy hp hb hs
  have H := ((approx_limit hθ A hx).const_mul p).add ((approx_limit hθ A hy).const_mul b)
  apply le_of_tendsto_of_tendsto' H (approx_limit hθ A hz)
  intro d
  have hi (r : ℝ) (hr : r ∈ xRange θ) := normalized_scale d hθ (range_info hθ hr).1 (range_info hθ hr).2.1
  rw [hi x hx, hi y hy, hi z hz]
  have hh := (logmass_convex d (show 0 < 2*θ by positivity)).2 (range_info hθ hx).1 (range_info hθ hy).1 hp hb hs
  change log (mass d (2*θ) z) ≤ p * log (mass d (2*θ) x) + b * log (mass d (2*θ) y) at hh
  have hd : 0 < ((d:ℝ)+1)^2 := by positivity
  field_simp
  linarith

end
end X1Poly

namespace X1Poly
open Real Filter Set Topology
open scoped Topology
open OMA.S_arxiv_2410_18818
noncomputable section

theorem incompatible {θ : ℝ} (hθ : 0 < θ) (hsmall : θ ≤ 1/100) : ¬ Approx θ := by
  intro A
  let S := Ioo (0:ℝ) 3 ∩ (lev θ) ⁻¹' Ioi 0
  have hS : IsOpen S := isOpen_Ioo.inter (isOpen_Ioi.preimage
    (continuous_iff_continuousAt.mpr fun q => (deriv_sums hθ q).1.continuousAt))
  have h2 : (2:ℝ) ∈ S := ⟨⟨by norm_num, by norm_num⟩,lev_two_pos hθ hsmall⟩
  let D := fun q => (2*θ + defSum θ q)*exp (lev θ q)
  have anti := (corrected_concave hθ A).antitoneOn_deriv fun x hx => (corrected_d hθ hx).differentiableAt
  have hD : AntitoneOn D S := by
    intro q hq r hr hqr
    have hq' := range_at hθ hq.1.1 hq.1.2 hq.2
    have hr' := range_at hθ hr.1.1 hr.1.2 hr.2
    have ord : wall θ q ≤ wall θ r := Real.exp_le_exp.mpr
      (neg_le_neg ((lev_anti hθ).antitoneOn hq.1.1.le hr.1.1.le hqr))
    simpa only [deriv_at_wall hθ hq.1.1 hq', deriv_at_wall hθ hr.1.1 hr', D]
      using anti hq' hr' ord
  have hh := deriv_sums hθ 2
  have hd : HasDerivAt D (2*curv θ 2*exp (lev θ 2)*(4-defSum θ 2-2*θ)) 2 := by
    apply (((hh.2.const_add (2*θ)).mul hh.1.exp)).congr_deriv
    ring
  have hneg := hD.derivWithin_nonpos (x := 2)
  rw [derivWithin_of_mem_nhds (hS.mem_nhds h2), hd.deriv] at hneg
  exact (not_le_of_gt (by positivity [curv_pos hθ (2:ℝ), deficit_two_bound hθ hsmall])) hneg

theorem complete : ¬ (∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ ε : ℝ, 0 < ε → ∀ δ : ℝ, 0 < δ →
    ∃ N : ℕ, ∀ d : ℕ, N ≤ d → ∀ θ s : ℝ, 0 < θ → θ < θ₀ → ε < s → s < typicalLevel θ →
      |normalizedLogTail d s θ - rateFunction s θ| < δ) := by
  rintro ⟨θ₀,h₀,h⟩
  let θ := min (θ₀/2) (1/100)
  have hp : 0 < θ := lt_min (by positivity) (by norm_num)
  have hs : θ ≤ 1/100 := min_le_right _ _
  have ht : θ < θ₀ := (min_le_left _ _).trans_lt (by linarith)
  apply incompatible hp hs
  intro ε hε δ hδ
  obtain ⟨N,hN⟩ := h ε hε δ hδ
  exact ⟨N, fun d hd s h1 h2 => hN d hd θ s hp ht h1 h2⟩

end
end X1Poly

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2410_18818.main) := by
  exact X1Poly.complete

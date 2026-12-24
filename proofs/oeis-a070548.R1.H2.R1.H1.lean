import OMAReductions.R_oeis_a070548_R1_H2_R1
import Mathlib

/-!
The difference of the two Möbius sign counts is the summatory Möbius function.
The reciprocal-zeta estimates and the Riesz–Perron formula come from
`RiemannHypothesis.beurling_nyman_criterion.R1.H1`. The difference of the Riesz
sums at `n + 1` and `n` recovers the exact summatory function. After shifting to
the right of the critical line, a derivative bound controls the difference of
the weights at low heights and separate bounds control it at high heights.
-/

namespace OMA.MoebiusSignCount

namespace BN1
open Complex ArithmeticFunction

/-- For `Re(s) > 1`, `∑' n : ℕ, (μ (n+1) : ℂ) / (n+1)^s = (riemannZeta s)⁻¹`. -/
lemma tsum_moebius_div_cpow_eq_inv_zeta {s : ℂ} (hs : 1 < s.re) :
    (∑' n : ℕ, (moebius (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) = (riemannZeta s)⁻¹ := by
  have hmul := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  have hzeta : LSeries (fun n => (ArithmeticFunction.zeta n : ℂ)) s = riemannZeta s := by
    rw [← LSeries_one_eq_riemannZeta hs]
    unfold LSeries LSeries.term
    congr 1 with n
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn, ArithmeticFunction.zeta_apply]
  change LSeries (fun n => (ArithmeticFunction.zeta n : ℂ)) s *
      LSeries (fun n => (moebius n : ℂ)) s = 1 at hmul
  rw [hzeta] at hmul
  have hL : LSeries (fun n => (moebius n : ℂ)) s = (riemannZeta s)⁻¹ :=
    eq_inv_of_mul_eq_one_right hmul
  rw [← hL]
  unfold LSeries LSeries.term
  have hsum : Summable (fun n : ℕ => if n = 0 then (0 : ℂ) else (moebius n : ℂ) / (n : ℂ) ^ s) := by
    have h0 := ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
    exact h0
  rw [Summable.tsum_eq_zero_add hsum]
  simp


end BN1

namespace BN2

open Complex MeasureTheory Set Filter Asymptotics
open scoped Topology

private noncomputable def fractionalPartTail : ℝ → ℂ :=
  (Ioi (1 : ℝ)).indicator (fun t => ((Int.fract t : ℝ) : ℂ))

private lemma norm_fract_le_one (t : ℝ) : ‖((Int.fract t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Int.fract_nonneg _)]
  exact (Int.fract_lt_one _).le

private lemma fractionalPartTail_locallyIntegrable :
    LocallyIntegrableOn fractionalPartTail (Ioi 0) := by
  refine (locallyIntegrableOn_const (1 : ℝ)).mono ?_ (ae_of_all _ ?_)
  · exact (measurable_fract.complex_ofReal.indicator measurableSet_Ioi).aestronglyMeasurable
  · intro t
    rw [norm_one]
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [fractionalPartTail, indicator_of_mem ht]; exact norm_fract_le_one t
    · simp [fractionalPartTail, indicator_of_notMem ht]

private lemma fract_mellin_differentiableOn :
    DifferentiableOn ℂ (fun s => mellin fractionalPartTail (-s)) {s : ℂ | 0 < s.re} := by
  intro s (hs : 0 < s.re)
  have htop : fractionalPartTail =O[atTop] fun t : ℝ => t ^ (-(0 : ℝ)) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    simpa [fractionalPartTail, ht] using norm_fract_le_one t
  have hbot : fractionalPartTail =O[𝓝[>] (0 : ℝ)] fun t : ℝ => t ^ (-(-s.re - 1)) := by
    refine (isBigO_zero _ _).congr' (EventuallyEq.symm ?_) EventuallyEq.rfl
    filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)] with t ht
    simp [fractionalPartTail, not_lt.mpr ht.le]
  exact ((mellin_differentiableAt_of_isBigO_rpow fractionalPartTail_locallyIntegrable
    htop (by simp [hs]) hbot (by simp)).comp s differentiableAt_id.neg).differentiableWithinAt

private lemma fract_mellin_eq (s : ℂ) :
    mellin fractionalPartTail (-s) =
      ∫ t : ℝ in Ioi 1, ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
  rw [mellin, ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  by_cases ht : 1 < t
  · have ht0 : 0 < t := by linarith
    simp [fractionalPartTail, ht, ht0, smul_eq_mul, show -s - 1 = -(s + 1) by ring, mul_comm]
  · have hn : t ∉ Ioi (1 : ℝ) := ht
    simp [fractionalPartTail, indicator_of_notMem hn]

private lemma integrable_fract_weight {s : ℂ} (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) (Ioi 1) := by
  have hpow : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-(s + 1))) (Ioi 1) :=
    integrableOn_Ioi_cpow_of_lt (by simp; linarith) zero_lt_one
  refine Integrable.mono hpow (measurable_fract.complex_ofReal.aestronglyMeasurable.restrict.mul
    hpow.aestronglyMeasurable) (ae_of_all _ fun t => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (norm_fract_le_one t)

private lemma zeta_eq_mellin_fract_of_one_lt {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = s / (s - 1) - s * mellin fractionalPartTail (-s) := by
  have hcount (n : ℕ) : (∑ k ∈ Finset.Icc 1 n, (1 : ℂ)) = n := by simp [Nat.card_Icc]
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, ‖(1 : ℂ)‖) =O[atTop]
      (fun n => (n : ℝ) ^ (1 : ℝ)) := by
    simpa [Nat.card_Icc] using (isBigO_refl (fun n : ℕ => (n : ℝ)) atTop)
  rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral' (1 : ℕ → ℂ) zero_le_one hs hO]
  simp_rw [Pi.one_apply, hcount]
  have hint : (∫ t : ℝ in Ioi 1, (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s + 1))) =
      ∫ t : ℝ in Ioi 1, (t : ℂ) ^ (-s) - ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) => ?_
    have ht0 : 0 < t := by linarith
    have hc : (t : ℂ) * (t : ℂ) ^ (-(s + 1)) = (t : ℂ) ^ (-s) := by
      conv_lhs => arg 1; rw [← Complex.cpow_one (t : ℂ)]
      rw [← Complex.cpow_add _ _ (ofReal_ne_zero.mpr ht0.ne'), show 1 + -(s+1) = -s by ring]
    have hf : (⌊t⌋₊ : ℂ) = (t : ℂ) - ((Int.fract t : ℝ) : ℂ) := by
      rw [← ofReal_natCast, natCast_floor_eq_intCast_floor ht0.le, ← ofReal_sub]
      congr 1
      exact (Int.self_sub_fract t).symm
    rw [hf, sub_mul, hc]
  rw [hint, integral_sub (integrableOn_Ioi_cpow_of_lt (by simpa using hs) zero_lt_one)
    (integrable_fract_weight (by linarith)), integral_Ioi_cpow_of_lt (by simpa using hs) zero_lt_one,
    fract_mellin_eq, ofReal_one, one_cpow]
  rw [show -s + 1 = -(s - 1) by ring, neg_div_neg_eq]
  ring

private lemma zeta_regularized_eq {s : ℂ} (h1 : s ≠ 1) :
    riemannZeta₁ s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul h1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr h1), one_mul]

private lemma zeta_eq_mellin_fract {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    riemannZeta s = s / (s - 1) - s * mellin fractionalPartTail (-s) := by
  let S : Set ℂ := {z | 0 < z.re}
  let F : ℂ → ℂ := fun z => z - (z - 1) * z * mellin fractionalPartTail (-z)
  have ho : IsOpen S := isOpen_lt continuous_const Complex.continuous_re
  have hconv : Convex ℝ S := by
    exact (convex_Ioi (0 : ℝ)).linear_preimage Complex.reLm
  have hd : DifferentiableOn ℂ F S :=
    differentiableOn_id.sub (((differentiableOn_id.sub_const 1).mul differentiableOn_id).mul
      fract_mellin_differentiableOn)
  have hpre (z : ℂ) (hz : 1 < z.re) : riemannZeta₁ z = F z := by
    have hz1 : z ≠ 1 := fun h => by subst z; simp at hz
    rw [zeta_regularized_eq hz1, zeta_eq_mellin_fract_of_one_lt hz]
    dsimp [F]
    field_simp [sub_ne_zero.mpr hz1]
  have heq : Set.EqOn riemannZeta₁ F S := by
    apply (differentiable_riemannZeta₁.differentiableOn.analyticOnNhd ho)
      |>.eqOn_of_preconnected_of_eventuallyEq (hd.analyticOnNhd ho) hconv.isPreconnected
      (z₀ := 2) (by simp [S])
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by simp)] with z hz
    exact hpre z hz
  have he := heq (show s ∈ S from hs)
  rw [zeta_regularized_eq h1] at he
  dsimp [F] at he
  apply (mul_left_cancel₀ (sub_ne_zero.mpr h1))
  rw [he]
  field_simp [sub_ne_zero.mpr h1]

/-- Polynomial bound on the half-plane `Re(s) ≥ 1/4` away from the pole. -/
theorem norm_riemannZeta_le_six_mul_norm {s : ℂ} (hre : (1 / 4 : ℝ) ≤ s.re)
    (h1 : (1 / 2 : ℝ) ≤ ‖s - 1‖) : ‖riemannZeta s‖ ≤ 6 * ‖s‖ := by
  have hs : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := fun h => by simp [h] at h1; linarith
  have hfrac : ‖mellin fractionalPartTail (-s)‖ ≤ 4 := by
    rw [fract_mellin_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hpow : -(s.re + 1) < -1 := by linarith
    refine (setIntegral_mono_on (integrable_fract_weight hs).norm
      (integrableOn_Ioi_rpow_of_lt hpow zero_lt_one) measurableSet_Ioi fun t ht => ?_).trans ?_
    · have ht0 : 0 < t := zero_lt_one.trans ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0, neg_re, add_re, one_re]
      exact mul_le_of_le_one_left (by positivity) (norm_fract_le_one t)
    · rw [integral_Ioi_rpow_of_lt hpow zero_lt_one, Real.one_rpow]
      have he : -(s.re + 1) + 1 = -s.re := by ring
      rw [he, neg_div_neg_eq, div_le_iff₀ hs]
      linarith
  have hdiv : ‖s / (s - 1)‖ ≤ 2 * ‖s‖ := by
    rw [norm_div]
    exact (div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) h1).trans_eq (by ring)
  rw [zeta_eq_mellin_fract hs hs1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  linarith [mul_le_mul_of_nonneg_left hfrac (norm_nonneg s)]

end BN2

namespace BN3

/-- Under `RiemannHypothesis`, `riemannZeta s ≠ 0` whenever `1/2 < s.re` and `s ≠ 1`. -/
lemma riemannZeta_ne_zero_of_rh (rh : RiemannHypothesis) {s : ℂ} (hre : (1 / 2 : ℝ) < s.re)
    (h1 : s ≠ 1) : riemannZeta s ≠ 0 := by
  intro hz
  have hnot : ¬∃ n : ℕ, s = -2 * ((n : ℂ) + 1) := by
    rintro ⟨n, rfl⟩
    have := congrArg Complex.re (rfl : (-2 * ((n : ℂ) + 1)) = (-2 * ((n : ℂ) + 1)))
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have heq := rh s hz hnot h1
  linarith

end BN3

namespace BN4
open MeasureTheory Set Filter Complex
open scoped Topology

/-- Removable-singularity inverse of `riemannZeta` (taking value `0` at the pole `s = 1`). -/
noncomputable def invZeta (z : ℂ) : ℂ :=
  if z = 1 then 0 else (riemannZeta z)⁻¹

lemma invZeta_of_ne_one {z : ℂ} (hz : z ≠ 1) : invZeta z = (riemannZeta z)⁻¹ :=
  if_neg hz

lemma invZeta_conj (z : ℂ) : invZeta (starRingEnd ℂ z) = starRingEnd ℂ (invZeta z) := by
  by_cases hz : z = 1
  · subst hz; simp [invZeta]
  · have hzc : starRingEnd ℂ z ≠ 1 := fun h => hz (by
      have := congrArg (starRingEnd ℂ) h; simpa using this)
    rw [invZeta_of_ne_one hzc, invZeta_of_ne_one hz, riemannZeta_conj, map_inv₀]

/-- `invZeta` is continuous at `1` since `riemannZeta` has a simple pole at `1`. -/
lemma continuousAt_invZeta_one : ContinuousAt invZeta 1 := by
  rw [ContinuousAt, show invZeta 1 = 0 by simp [invZeta]]
  have hr := riemannZeta_residue_one
  have hid : Tendsto (fun s : ℂ => s - 1) (𝓝[≠] 1) (𝓝 0) := by
    have hcont : Continuous (fun s : ℂ => s - 1) := by fun_prop
    have ht := (hcont.continuousAt (x := (1 : ℂ))).tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
    simpa using ht
  have hdiv : Tendsto (fun s : ℂ => (s - 1) / ((s - 1) * riemannZeta s)) (𝓝[≠] 1) (𝓝 (0 / 1)) :=
    hid.div hr one_ne_zero
  rw [zero_div] at hdiv
  have hinv_nhds : Tendsto invZeta (𝓝[≠] 1) (𝓝 0) := by
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 1)
    rw [invZeta_of_ne_one hs]
    have hsub : s - 1 ≠ 0 := sub_ne_zero.mpr hs
    field_simp [hsub]
  rw [Metric.tendsto_nhds] at hinv_nhds ⊢
  intro ε hε
  have hev := hinv_nhds ε hε
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with s hs
  by_cases h1 : s = 1
  · subst h1; simpa [invZeta] using hε
  · exact hs h1

/-- Under `RiemannHypothesis`, `invZeta` is holomorphic on `{z : ℂ | 1/2 < z.re}`. -/
theorem differentiableOn_invZeta (rh : RiemannHypothesis) :
    DifferentiableOn ℂ invZeta {z : ℂ | (1 / 2 : ℝ) < z.re} := by
  have hopen : IsOpen {z : ℂ | (1 / 2 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  intro z hz
  by_cases h1 : z = 1
  · subst h1
    have hpunct : ∀ᶠ w in 𝓝[≠] (1 : ℂ), DifferentiableAt ℂ invZeta w := by
      have hmem : {w : ℂ | (1 / 2 : ℝ) < w.re} ∈ 𝓝 (1 : ℂ) := hopen.mem_nhds (by simp; norm_num)
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with w hw (hw1 : w ≠ 1)
      have hne0 : riemannZeta w ≠ 0 := BN3.riemannZeta_ne_zero_of_rh rh hw hw1
      have hdiff_inv : DifferentiableAt ℂ (fun u => (riemannZeta u)⁻¹) w :=
        (differentiableAt_riemannZeta hw1).inv hne0
      refine hdiff_inv.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ne.mem_nhds hw1] with u hu
      exact invZeta_of_ne_one hu
    exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hpunct
      continuousAt_invZeta_one).differentiableAt.differentiableWithinAt
  · have hne0 : riemannZeta z ≠ 0 := BN3.riemannZeta_ne_zero_of_rh rh hz h1
    have hdiff_inv : DifferentiableAt ℂ (fun u => (riemannZeta u)⁻¹) z :=
      (differentiableAt_riemannZeta h1).inv hne0
    have heq : invZeta =ᶠ[𝓝 z] fun u => (riemannZeta u)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds h1] with u hu
      exact invZeta_of_ne_one hu
    exact (hdiff_inv.congr_of_eventuallyEq heq).differentiableWithinAt

/-- Borel-Caratheodory theorem on closed disks. -/
theorem borel_caratheodory {f : ℂ → ℂ} {z₀ : ℂ} {r R M : ℝ}
    (hr : 0 < r) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.closedBall z₀ R))
    (hM : ∀ z ∈ Metric.closedBall z₀ R, (f z).re ≤ M) :
    ∀ z ∈ Metric.closedBall z₀ r, ‖f z - f z₀‖ ≤ 2 * r / (R - r) * (M - (f z₀).re) := by
  have hR : 0 < R := lt_trans hr hrR
  intro z hz
  suffices hδ : ∀ δ : ℝ, 0 < δ → ‖f z - f z₀‖ ≤ 2 * r / (R - r) * (M - (f z₀).re + δ) by
    by_contra hlt
    push Not at hlt
    set gap : ℝ := ‖f z - f z₀‖ - 2 * r / (R - r) * (M - (f z₀).re)
    have hgap : 0 < gap := sub_pos.mpr hlt
    have hfac : 0 < 2 * r / (R - r) := div_pos (by linarith) (sub_pos.mpr hrR)
    set δ : ℝ := gap / (2 * (2 * r / (R - r)))
    have hδpos : 0 < δ := div_pos hgap (by positivity)
    have hle := hδ δ hδpos
    have hmul : 2 * r / (R - r) * δ = gap / 2 := by
      dsimp [δ]; field_simp [hfac.ne', (sub_pos.mpr hrR).ne']
    linarith
  intro δ hδ
  set A : ℝ := M - (f z₀).re + δ
  have hA_pos : 0 < A := by
    have h0 := hM z₀ (Metric.mem_closedBall_self hR.le)
    linarith
  let g : ℂ → ℂ := fun w => (f w - f z₀) / ((2 * A : ℂ) - (f w - f z₀))
  have hden_ne : ∀ w ∈ Metric.closedBall z₀ R, (2 * A : ℂ) - (f w - f z₀) ≠ 0 := by
    intro w hw h0
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re,
      Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
    have hMw := hM w hw
    linarith
  have hg_le1 : ∀ w ∈ Metric.closedBall z₀ R, ‖g w‖ ≤ 1 := by
    intro w hw
    dsimp [g]
    rw [norm_div, div_le_one (norm_pos_iff.mpr (hden_ne w hw))]
    have hsq : ‖f w - f z₀‖ ^ 2 ≤ ‖(2 * A : ℂ) - (f w - f z₀)‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      have hMw := hM w hw
      have hre1 : ((2 * A : ℂ) - (f w - f z₀)).re = 2 * A - ((f w).re - (f z₀).re) := by simp
      have him1 : ((2 * A : ℂ) - (f w - f z₀)).im = -((f w).im - (f z₀).im) := by simp
      rw [hre1, him1, Complex.sub_re, Complex.sub_im]
      nlinarith
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  have hg_diff : DifferentiableOn ℂ g (Metric.closedBall z₀ R) := by
    intro w hw
    have hf' := (hf w hw).sub (differentiableWithinAt_const (f z₀))
    have hden' := (differentiableWithinAt_const (2 * A : ℂ)).sub hf'
    exact hf'.div hden' (hden_ne w hw)
  have hg_z0 : g z₀ = 0 := by simp [g]
  have hg_diffAt : DifferentiableAt ℂ g z₀ :=
    hg_diff.differentiableAt (Metric.closedBall_mem_nhds z₀ hR)
  let h : ℂ → ℂ := fun w => if w = z₀ then deriv g z₀ else g w / (w - z₀)
  have hh_cont_z0 : ContinuousAt h z₀ := by
    rw [ContinuousAt, show h z₀ = deriv g z₀ by simp [h]]
    have hd := hg_diffAt.hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope] at hd
    have hd' : Tendsto (fun w => g w / (w - z₀)) (𝓝[≠] z₀) (𝓝 (deriv g z₀)) := by
      refine hd.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with w (hw : w ≠ z₀)
      simp [slope, vsub_eq_sub, hg_z0, smul_eq_mul, div_eq_inv_mul]
    rw [Metric.tendsto_nhds] at hd' ⊢
    intro ε hε
    have hev := hd' ε hε
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with w hw
    by_cases h0 : w = z₀
    · subst h0; simpa [h] using hε
    · simpa [h, h0] using hw h0
  have hh_diff_ball : DifferentiableOn ℂ h (Metric.ball z₀ R) := by
    intro w hw
    rcases eq_or_ne w z₀ with rfl | h0
    · have hpunct : ∀ᶠ u in 𝓝[≠] w, DifferentiableAt ℂ h u := by
        filter_upwards [nhdsWithin_le_nhds (Metric.isOpen_ball.mem_nhds hw),
          self_mem_nhdsWithin] with u hu (hu0 : u ≠ w)
        have hgu : DifferentiableAt ℂ g u :=
          hg_diff.differentiableAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hu)
            Metric.ball_subset_closedBall)
        have hq : DifferentiableAt ℂ (fun v => g v / (v - w)) u :=
          hgu.div (differentiableAt_id.sub (differentiableAt_const w)) (sub_ne_zero.mpr hu0)
        refine hq.congr_of_eventuallyEq ?_
        filter_upwards [isOpen_ne.mem_nhds hu0] with v hv
        exact if_neg hv
      exact (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt hpunct
        hh_cont_z0).differentiableAt.differentiableWithinAt
    · have hgu : DifferentiableAt ℂ g w :=
        hg_diff.differentiableAt (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw)
          Metric.ball_subset_closedBall)
      have hq : DifferentiableAt ℂ (fun v => g v / (v - z₀)) w :=
        hgu.div (differentiableAt_id.sub (differentiableAt_const z₀)) (sub_ne_zero.mpr h0)
      have heq : h =ᶠ[𝓝 w] fun v => g v / (v - z₀) := by
        filter_upwards [isOpen_ne.mem_nhds h0] with v hv
        exact if_neg hv
      exact (hq.congr_of_eventuallyEq heq).differentiableWithinAt
  have hh_cont_cl : ContinuousOn h (closure (Metric.ball z₀ R)) := by
    intro w hw
    rw [closure_ball z₀ hR.ne'] at hw
    rcases eq_or_ne w z₀ with rfl | h0
    · exact hh_cont_z0.continuousWithinAt
    · have hcont_g : ContinuousWithinAt g (Metric.closedBall z₀ R) w :=
        (hg_diff w hw).continuousWithinAt
      have hcont_q : ContinuousWithinAt (fun v => g v / (v - z₀)) (Metric.closedBall z₀ R) w :=
        hcont_g.div (continuousWithinAt_id.sub continuousWithinAt_const) (sub_ne_zero.mpr h0)
      rw [closure_ball z₀ hR.ne']
      refine hcont_q.congr_of_eventuallyEq ?_ (if_neg h0)
      filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds h0)] with v hv
      exact if_neg hv
  have hh_front : ∀ w ∈ frontier (Metric.ball z₀ R), ‖h w‖ ≤ 1 / R := by
    intro w hw
    have hcl : dist w z₀ ≤ R := by
      have := hw.1; rwa [closure_ball z₀ hR.ne', Metric.mem_closedBall] at this
    have hnot : ¬ dist w z₀ < R := by
      have := hw.2; rwa [Metric.isOpen_ball.interior_eq, Metric.mem_ball] at this
    have hsp : ‖w - z₀‖ = R := by
      rw [← dist_eq_norm]; exact le_antisymm hcl (not_lt.mp hnot)
    have hne : w ≠ z₀ := fun h0 => by rw [h0, sub_self, norm_zero] at hsp; linarith
    have hw_cl : w ∈ Metric.closedBall z₀ R := by
      rw [Metric.mem_closedBall, dist_eq_norm, hsp]
    dsimp [h]
    rw [if_neg hne, norm_div, hsp]
    exact div_le_div_of_nonneg_right (hg_le1 w hw_cl) hR.le
  have hz_cl : z ∈ closure (Metric.ball z₀ R) := by
    rw [closure_ball z₀ hR.ne']
    exact Metric.closedBall_subset_closedBall hrR.le hz
  have hh_max : ‖h z‖ ≤ 1 / R :=
    Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      ⟨hh_diff_ball, hh_cont_cl⟩ hh_front hz_cl
  have hgz : ‖g z‖ ≤ r / R := by
    by_cases h0 : z = z₀
    · subst h0; simp [hg_z0]; positivity
    · have hhz := hh_max
      dsimp [h] at hhz
      rw [if_neg h0, norm_div] at hhz
      have hz_dist : ‖z - z₀‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using hz
      have hpos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h0)
      have := (div_le_iff₀ hpos).mp hhz
      calc ‖g z‖ ≤ 1 / R * ‖z - z₀‖ := this
        _ ≤ 1 / R * r := mul_le_mul_of_nonneg_left hz_dist (by positivity)
        _ = r / R := by ring
  have hden_pos : 0 < ‖(2 * A : ℂ) - (f z - f z₀)‖ :=
    norm_pos_iff.mpr (hden_ne z (Metric.closedBall_subset_closedBall hrR.le hz))
  dsimp [g] at hgz
  rw [norm_div, div_le_iff₀ hden_pos] at hgz
  have htri : ‖(2 * A : ℂ) - (f z - f z₀)‖ ≤ 2 * A + ‖f z - f z₀‖ := by
    calc ‖(2 * A : ℂ) - (f z - f z₀)‖
        ≤ ‖(2 * A : ℂ)‖ + ‖f z - f z₀‖ := norm_sub_le _ _
      _ = 2 * A + ‖f z - f z₀‖ := by
          rw [show (2 * A : ℂ) = ((2 * A : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hkey : ‖f z - f z₀‖ ≤ r / R * (2 * A + ‖f z - f z₀‖) :=
    hgz.trans (mul_le_mul_of_nonneg_left htri (by positivity))
  have hrearr : (R - r) * ‖f z - f z₀‖ ≤ 2 * r * A := by
    have hmul := mul_le_mul_of_nonneg_left hkey hR.le
    have : R * (r / R * (2 * A + ‖f z - f z₀‖)) = r * (2 * A + ‖f z - f z₀‖) := by
      field_simp [hR.ne']
    linarith
  have hRsub : 0 < R - r := sub_pos.mpr hrR
  rw [div_mul_eq_mul_div, le_div_iff₀ hRsub]
  linarith

set_option maxHeartbeats 600000 in
/-- Hadamard three-circles theorem on closed disks. -/
theorem hadamard_three_circles {f : ℂ → ℂ} {z₀ : ℂ} {r₁ r₂ r₃ M₁ M₃ : ℝ}
    (hr₁ : 0 < r₁) (h12 : r₁ < r₂) (h23 : r₂ < r₃)
    (hM₁ : 1 ≤ M₁) (hM₃ : 1 ≤ M₃)
    (hf : DifferentiableOn ℂ f (Metric.closedBall z₀ r₃))
    (h1 : ∀ z, ‖z - z₀‖ = r₁ → ‖f z‖ ≤ M₁)
    (h3 : ∀ z, ‖z - z₀‖ = r₃ → ‖f z‖ ≤ M₃) :
    ∀ z ∈ Metric.closedBall z₀ r₂,
      ‖f z‖ ≤ M₁ ^ (1 - Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) *
              M₃ ^ (Real.log (r₂ / r₁) / Real.log (r₃ / r₁)) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ h12
  have hr₃ : 0 < r₃ := lt_trans hr₂ h23
  have hM₁_pos : 0 < M₁ := by linarith
  have hM₃_pos : 0 < M₃ := by linarith
  set α : ℝ := Real.log (r₂ / r₁) / Real.log (r₃ / r₁)
  set B : ℝ := M₁ ^ (1 - α) * M₃ ^ α
  have hlog31 : 0 < Real.log (r₃ / r₁) := Real.log_pos ((one_lt_div hr₁).mpr (lt_trans h12 h23))
  -- First prove the bound on the sphere `‖z - z₀‖ = r₂`.
  have hsphere : ∀ z, ‖z - z₀‖ = r₂ → ‖f z‖ ≤ B := by
    intro z hz
    set w₀ : ℂ := z - z₀
    have hw₀ : ‖w₀‖ = r₂ := hz
    let U : Set ℂ := {w : ℂ | r₁ < ‖w‖ ∧ ‖w‖ < r₃}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hU_bdd : Bornology.IsBounded U := by
      refine Metric.isBounded_ball (x := (0 : ℂ)) (r := r₃) |>.subset fun w hw => ?_
      simpa [Metric.mem_ball, dist_zero_right] using hw.2
    have hU_cl_sub : closure U ⊆ {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₃} := by
      refine closure_minimal (fun w hw => ⟨hw.1.le, hw.2.le⟩) ?_
      exact (isClosed_le continuous_const continuous_norm).inter
        (isClosed_le continuous_norm continuous_const)
    have hU_front_sub : frontier U ⊆ {w : ℂ | ‖w‖ = r₁ ∨ ‖w‖ = r₃} := by
      intro w hw
      have hcl := hU_cl_sub hw.1
      have hnot : w ∉ U := by
        have := hw.2; rwa [hU_open.interior_eq] at this
      by_contra hne
      rw [Set.mem_ofPred_eq, not_or] at hne
      exact hnot ⟨lt_of_le_of_ne hcl.1 (Ne.symm hne.1), lt_of_le_of_ne hcl.2 hne.2⟩
    have hrat : ∀ (p : ℤ) (q : ℕ), 0 < q →
        ‖f z‖ ≤ max ((r₁ / r₂) ^ ((p : ℝ) / (q : ℝ)) * M₁)
                    ((r₃ / r₂) ^ ((p : ℝ) / (q : ℝ)) * M₃) := by
      intro p q hq
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      let G : ℂ → ℂ := fun w => w ^ p * (f (z₀ + w)) ^ q
      have hG_diff_cl : DifferentiableOn ℂ G {w : ℂ | r₁ ≤ ‖w‖ ∧ ‖w‖ ≤ r₃} := by
        intro w hw
        have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr₁ hw.1)
        have h1d : DifferentiableAt ℂ (fun u : ℂ => u ^ p) w :=
          differentiableAt_zpow.mpr (Or.inl hw0)
        have hmem : z₀ + w ∈ Metric.closedBall z₀ r₃ := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hw.2
        have h2d : DifferentiableWithinAt ℂ (fun u : ℂ => f (z₀ + u))
            {u : ℂ | r₁ ≤ ‖u‖ ∧ ‖u‖ ≤ r₃} w := by
          refine (hf (z₀ + w) hmem).comp w
            ((differentiableWithinAt_const z₀).add differentiableWithinAt_id) ?_
          intro u hu
          simpa [Metric.mem_closedBall, dist_eq_norm] using hu.2
        exact h1d.differentiableWithinAt.mul (h2d.pow q)
      have hG_dc : DiffContOnCl ℂ G U :=
        ⟨hG_diff_cl.mono (fun w hw => ⟨hw.1.le, hw.2.le⟩),
         (hG_diff_cl.mono hU_cl_sub).continuousOn⟩
      set Cpq : ℝ := max (r₁ ^ p * M₁ ^ q) (r₃ ^ p * M₃ ^ q)
      have hG_front : ∀ w ∈ frontier U, ‖G w‖ ≤ Cpq := by
        intro w hw
        have hfz_bound : ∀ r M : ℝ, (∀ u, ‖u - z₀‖ = r → ‖f u‖ ≤ M) →
            ‖w‖ = r → ‖G w‖ ≤ r ^ p * M ^ q := by
          intro r M hM_sp hwr
          dsimp [G]
          rw [norm_mul, norm_zpow, norm_pow, hwr]
          have hfu : ‖f (z₀ + w)‖ ≤ M := hM_sp (z₀ + w) (by simpa using hwr)
          have hrp : 0 ≤ r ^ p := zpow_nonneg (by rw [← hwr]; exact norm_nonneg w) p
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hfu q) hrp
        rcases hU_front_sub hw with hr1 | hr3
        · exact (hfz_bound r₁ M₁ h1 hr1).trans (le_max_left _ _)
        · exact (hfz_bound r₃ M₃ h3 hr3).trans (le_max_right _ _)
      have hw₀_cl : w₀ ∈ closure U := subset_closure ⟨by rw [hw₀]; exact h12, by rw [hw₀]; exact h23⟩
      have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hG_dc hG_front hw₀_cl
      dsimp [G] at hmax
      rw [show z₀ + w₀ = z by dsimp [w₀]; ring, norm_mul, norm_zpow, norm_pow, hw₀] at hmax
      have hr2p_pos : 0 < r₂ ^ p := zpow_pos hr₂ p
      have hpow_le : ‖f z‖ ^ q ≤ max ((r₁ / r₂) ^ p * M₁ ^ q) ((r₃ / r₂) ^ p * M₃ ^ q) := by
        have hdiv : ‖f z‖ ^ q ≤ Cpq / r₂ ^ p := (le_div_iff₀' hr2p_pos).mpr hmax
        have hmax_div : Cpq / r₂ ^ p = max ((r₁ ^ p * M₁ ^ q) / r₂ ^ p) ((r₃ ^ p * M₃ ^ q) / r₂ ^ p) := by
          dsimp [Cpq]
          rcases le_total (r₁ ^ p * M₁ ^ q) (r₃ ^ p * M₃ ^ q) with h | h
          · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h hr2p_pos.le)]
          · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h hr2p_pos.le)]
        calc ‖f z‖ ^ q ≤ Cpq / r₂ ^ p := hdiv
          _ = max ((r₁ ^ p * M₁ ^ q) / r₂ ^ p) ((r₃ ^ p * M₃ ^ q) / r₂ ^ p) := hmax_div
          _ = max ((r₁ / r₂) ^ p * M₁ ^ q) ((r₃ / r₂) ^ p * M₃ ^ q) := by
              congr 1 <;> rw [div_zpow] <;> ring
      have hroot : ∀ r M : ℝ, 0 < r → 0 < M →
          ‖f z‖ ^ q ≤ (r / r₂) ^ p * M ^ q → ‖f z‖ ≤ (r / r₂) ^ ((p : ℝ) / (q : ℝ)) * M := by
        intro r M hr hM hle
        have hpos_rhs : 0 < (r / r₂) ^ ((p : ℝ) / (q : ℝ)) * M :=
          mul_pos (Real.rpow_pos_of_pos (div_pos hr hr₂) _) hM
        have hrhs_pow : ((r / r₂) ^ ((p : ℝ) / (q : ℝ)) * M) ^ q = (r / r₂) ^ p * M ^ q := by
          rw [mul_pow, ← Real.rpow_natCast ((r / r₂) ^ _), ← Real.rpow_mul (div_pos hr hr₂).le,
            div_mul_cancel₀ _ hq_pos.ne', Real.rpow_intCast]
        rw [← hrhs_pow] at hle
        exact le_of_pow_le_pow_left₀ hq.ne' hpos_rhs.le hle
      rcases le_total ((r₁ / r₂) ^ p * M₁ ^ q) ((r₃ / r₂) ^ p * M₃ ^ q) with hle | hle
      · rw [max_eq_right hle] at hpow_le
        exact (hroot r₃ M₃ hr₃ hM₃_pos hpow_le).trans (le_max_right _ _)
      · rw [max_eq_left hle] at hpow_le
        exact (hroot r₁ M₁ hr₁ hM₁_pos hpow_le).trans (le_max_left _ _)
    set a : ℝ := -Real.log (M₃ / M₁) / Real.log (r₃ / r₁)
    have hseq : Tendsto (fun n : ℕ => ((⌊a * (n + 1 : ℕ)⌋ : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ))
        atTop (𝓝 a) := by
      have hbound : ∀ n : ℕ,
          |((⌊a * ((n + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ) - a| ≤ 1 / ((n : ℝ) + 1) := by
        intro n
        have hn : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        have hfl1 : (⌊a * ((n + 1 : ℕ) : ℝ)⌋ : ℝ) ≤ a * ((n + 1 : ℕ) : ℝ) := Int.floor_le _
        have hfl2 : a * ((n + 1 : ℕ) : ℝ) - 1 < (⌊a * ((n + 1 : ℕ) : ℝ)⌋ : ℝ) :=
          Int.sub_one_lt_floor _
        have hrew : ((⌊a * ((n + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ) - a =
            (((⌊a * ((n + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) - a * ((n + 1 : ℕ) : ℝ)) / ((n + 1 : ℕ) : ℝ) := by
          field_simp [hn.ne']
        rw [hrew, abs_div, abs_of_pos hn]
        push_cast at hfl1 hfl2 ⊢
        exact div_le_div_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (by positivity)
      have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by simpa [Real.norm_eq_abs] using hbound n) h0
    let Φ : ℝ → ℝ := fun t => max ((r₁ / r₂) ^ t * M₁) ((r₃ / r₂) ^ t * M₃)
    have hΦ_cont : Continuous Φ :=
      ((continuous_const.rpow continuous_id (fun _ => Or.inl (div_pos hr₁ hr₂).ne')).mul
        continuous_const).max
      ((continuous_const.rpow continuous_id (fun _ => Or.inl (div_pos hr₃ hr₂).ne')).mul
        continuous_const)
    have hlim : Tendsto (fun n : ℕ => Φ (((⌊a * ((n + 1 : ℕ) : ℝ)⌋ : ℤ) : ℝ) / ((n + 1 : ℕ) : ℝ)))
        atTop (𝓝 (Φ a)) := (hΦ_cont.continuousAt).tendsto.comp hseq
    have hle_a : ‖f z‖ ≤ Φ a :=
      ge_of_tendsto hlim (Eventually.of_forall fun n => hrat ⌊a * ((n + 1 : ℕ) : ℝ)⌋ (n + 1) (Nat.succ_pos n))
    have hB_pos : 0 < B := mul_pos (Real.rpow_pos_of_pos hM₁_pos _) (Real.rpow_pos_of_pos hM₃_pos _)
    have hΦ1 : (r₁ / r₂) ^ a * M₁ = B := by
      rw [← Real.log_injOn_pos.eq_iff (mul_pos (Real.rpow_pos_of_pos (div_pos hr₁ hr₂) _) hM₁_pos) hB_pos,
        Real.log_mul (Real.rpow_pos_of_pos (div_pos hr₁ hr₂) _).ne' hM₁_pos.ne',
        Real.log_rpow (div_pos hr₁ hr₂),
        Real.log_mul (Real.rpow_pos_of_pos hM₁_pos _).ne' (Real.rpow_pos_of_pos hM₃_pos _).ne',
        Real.log_rpow hM₁_pos, Real.log_rpow hM₃_pos,
        Real.log_div hr₁.ne' hr₂.ne']
      dsimp [a, α]
      rw [Real.log_div hr₂.ne' hr₁.ne', Real.log_div hr₃.ne' hr₁.ne', Real.log_div hM₃_pos.ne' hM₁_pos.ne']
      have hne : Real.log r₃ - Real.log r₁ ≠ 0 := by
        rw [← Real.log_div hr₃.ne' hr₁.ne']; exact hlog31.ne'
      field_simp [hne]
      ring
    have hΦ3 : (r₃ / r₂) ^ a * M₃ = B := by
      rw [← Real.log_injOn_pos.eq_iff (mul_pos (Real.rpow_pos_of_pos (div_pos hr₃ hr₂) _) hM₃_pos) hB_pos,
        Real.log_mul (Real.rpow_pos_of_pos (div_pos hr₃ hr₂) _).ne' hM₃_pos.ne',
        Real.log_rpow (div_pos hr₃ hr₂),
        Real.log_mul (Real.rpow_pos_of_pos hM₁_pos _).ne' (Real.rpow_pos_of_pos hM₃_pos _).ne',
        Real.log_rpow hM₁_pos, Real.log_rpow hM₃_pos,
        Real.log_div hr₃.ne' hr₂.ne']
      dsimp [a, α]
      rw [Real.log_div hr₂.ne' hr₁.ne', Real.log_div hr₃.ne' hr₁.ne', Real.log_div hM₃_pos.ne' hM₁_pos.ne']
      have hne : Real.log r₃ - Real.log r₁ ≠ 0 := by
        rw [← Real.log_div hr₃.ne' hr₁.ne']; exact hlog31.ne'
      field_simp [hne]
      ring
    have hΦa : Φ a = B := by dsimp [Φ]; rw [hΦ1, hΦ3, max_self]
    rwa [hΦa] at hle_a
  -- Extend from sphere `r₂` to `closedBall z₀ r₂` by Maximum Modulus Principle.
  have hdc : DiffContOnCl ℂ f (Metric.ball z₀ r₂) := by
    refine ⟨hf.mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall h23.le)), ?_⟩
    rw [closure_ball z₀ hr₂.ne']
    exact (hf.mono (Metric.closedBall_subset_closedBall h23.le)).continuousOn
  have hfront : ∀ z ∈ frontier (Metric.ball z₀ r₂), ‖f z‖ ≤ B := fun z hz => by
    have hcl : dist z z₀ ≤ r₂ := by
      have := hz.1; rwa [closure_ball z₀ hr₂.ne', Metric.mem_closedBall] at this
    have hnot : ¬ dist z z₀ < r₂ := by
      have := hz.2; rwa [Metric.isOpen_ball.interior_eq, Metric.mem_ball] at this
    exact hsphere z (by rw [← dist_eq_norm]; exact le_antisymm hcl (not_lt.mp hnot))
  intro z hz
  exact Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball hdc hfront
    (by rwa [closure_ball z₀ hr₂.ne'])

/-- Elementary tail bound `‖ζ(z) - 1‖ ≤ 3/4` for `2 ≤ z.re`. -/
lemma norm_zeta_sub_one_le_of_two_le_re {z : ℂ} (hz : 2 ≤ z.re) :
    ‖riemannZeta z - 1‖ ≤ 3 / 4 := by
  have hz1 : 1 < z.re := by linarith
  have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ z) := Complex.summable_one_div_nat_cpow.mpr hz1
  rw [zeta_eq_tsum_one_div_nat_cpow hz1]
  have h01 : ∑' n : ℕ, 1 / (n : ℂ) ^ z =
      1 / (0 : ℂ) ^ z + (1 / (1 : ℂ) ^ z + ∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℂ) ^ z) := by
    rw [Summable.tsum_eq_zero_add hsum]
    have hsum1 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ z) :=
      hsum.comp_injective Nat.succ_injective
    rw [Summable.tsum_eq_zero_add hsum1]
    simp [Nat.add_assoc]
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz; linarith
  rw [h01, Complex.zero_cpow hz0, div_zero, zero_add, Complex.one_cpow, div_one, add_sub_cancel_left]
  have hsum2 : Summable (fun n : ℕ => 1 / ((n + 2 : ℕ) : ℂ) ^ z) :=
    hsum.comp_injective (add_left_injective 2)
  have hreal_sum : Summable (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) := by
    have := (Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 2)).comp_injective
      (add_left_injective 2)
    refine this.congr fun n => ?_
    simp [one_div]
  have hnorm_le : ∀ n : ℕ, ‖1 / ((n + 2 : ℕ) : ℂ) ^ z‖ ≤ 1 / ((n + 2 : ℕ) : ℝ) ^ 2 := by
    intro n
    have hn_pos : (0 : ℝ) < (n + 2 : ℕ) := by positivity
    rw [norm_div, norm_one, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    have hge : ((n + 2 : ℕ) : ℝ) ^ (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) ^ z.re :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n + 2)) hz
    rw [Real.rpow_two] at hge
    exact one_div_le_one_div_of_le (by positivity) hge
  have htsum_le : ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤ 3 / 4 := by
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 ≤ 3 / 4 := by
      intro N
      cases N with
      | zero => simp; norm_num
      | succ N =>
        rw [Finset.sum_range_succ']
        have h0 : (1 : ℝ) / ((0 + 2 : ℕ) : ℝ) ^ 2 = 1 / 4 := by norm_num
        rw [h0]
        have htail : ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 + 2 : ℕ) : ℝ) ^ 2 ≤ 1 / 2 := by
          calc ∑ k ∈ Finset.range N, (1 : ℝ) / ((k + 1 + 2 : ℕ) : ℝ) ^ 2
              ≤ ∑ k ∈ Finset.range N, (1 / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ)) := by
                refine Finset.sum_le_sum fun k _ => ?_
                have h2 : (0 : ℝ) < (k + 2 : ℕ) := by positivity
                have h3 : (0 : ℝ) < (k + 3 : ℕ) := by positivity
                have heq : 1 / ((k + 2 : ℕ) : ℝ) - 1 / ((k + 3 : ℕ) : ℝ) =
                    1 / (((k + 2 : ℕ) : ℝ) * ((k + 3 : ℕ) : ℝ)) := by
                  field_simp [h2.ne', h3.ne']; push_cast; ring
                rw [heq]
                exact one_div_le_one_div_of_le (mul_pos h2 h3) (by push_cast; nlinarith)
            _ = 1 / ((0 + 2 : ℕ) : ℝ) - 1 / ((N + 2 : ℕ) : ℝ) := by
                induction N with
                | zero => simp
                | succ N ih =>
                  rw [Finset.sum_range_succ, ih]
                  push_cast; ring
            _ ≤ 1 / 2 := by
                have : (0 : ℝ) ≤ 1 / ((N + 2 : ℕ) : ℝ) := by positivity
                norm_num at this ⊢; linarith
        linarith
    exact le_of_tendsto hreal_sum.hasSum.tendsto_sum_nat (Eventually.of_forall hpart)
  calc ‖∑' n : ℕ, 1 / ((n + 2 : ℕ) : ℂ) ^ z‖
      ≤ ∑' n : ℕ, ‖1 / ((n + 2 : ℕ) : ℂ) ^ z‖ := norm_tsum_le_tsum_norm hsum2.norm
    _ ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 :=
        Summable.tsum_le_tsum hnorm_le hsum2.norm hreal_sum
    _ ≤ 3 / 4 := htsum_le

lemma norm_zeta_ge_quarter_of_two_le_re {z : ℂ} (hz : 2 ≤ z.re) :
    (1 / 4 : ℝ) ≤ ‖riemannZeta z‖ := by
  have h := norm_zeta_sub_one_le_of_two_le_re hz
  have htri : (1 : ℝ) ≤ ‖riemannZeta z‖ + ‖riemannZeta z - 1‖ := by
    simpa [norm_one, norm_sub_rev] using norm_le_norm_add_norm_sub' (1 : ℂ) (riemannZeta z)
  linarith

lemma norm_zeta_le_two_of_two_le_re {z : ℂ} (hz : 2 ≤ z.re) :
    ‖riemannZeta z‖ ≤ 2 := by
  have h := norm_zeta_sub_one_le_of_two_le_re hz
  have htri : ‖riemannZeta z‖ ≤ ‖riemannZeta z - 1‖ + 1 := by
    simpa [norm_one] using norm_add_le (riemannZeta z - 1) 1
  linarith

lemma riemannZeta_mem_slitPlane_of_two_le_re {z : ℂ} (hz : 2 ≤ z.re) :
    riemannZeta z ∈ Complex.slitPlane := by
  left
  have h := norm_zeta_sub_one_le_of_two_le_re hz
  have hre : |(riemannZeta z - 1).re| ≤ ‖riemannZeta z - 1‖ := Complex.abs_re_le_norm _
  rw [Complex.sub_re, Complex.one_re, abs_le] at hre
  linarith

lemma norm_log_zeta_le_six_of_two_le_re {z : ℂ} (hz : 2 ≤ z.re) :
    ‖Complex.log (riemannZeta z)‖ ≤ 6 := by
  have hge := norm_zeta_ge_quarter_of_two_le_re hz
  have hle := norm_zeta_le_two_of_two_le_re hz
  have hpos : 0 < ‖riemannZeta z‖ := by linarith
  have hlog_abs : |Real.log ‖riemannZeta z‖| ≤ 2 := by
    rw [abs_le]
    have h4 : (4 : ℝ) ≤ Real.exp 2 := by
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      have he1 := Real.add_one_le_exp (1 : ℝ)
      nlinarith [Real.exp_pos 1]
    have hlog4 : Real.log 4 ≤ 2 := by
      calc Real.log 4 ≤ Real.log (Real.exp 2) := Real.log_le_log (by norm_num) h4
        _ = 2 := Real.log_exp 2
    constructor
    · have : Real.log (1 / 4) ≤ Real.log ‖riemannZeta z‖ := Real.log_le_log (by norm_num) hge
      rw [one_div, Real.log_inv] at this
      linarith
    · have : Real.log ‖riemannZeta z‖ ≤ Real.log 2 := Real.log_le_log hpos hle
      have : Real.log 2 ≤ Real.log 4 := Real.log_le_log (by norm_num) (by norm_num)
      linarith
  have hnorm : ‖Complex.log (riemannZeta z)‖ ≤ |Real.log ‖riemannZeta z‖| + |(riemannZeta z).arg| := by
    have := Complex.norm_le_abs_re_add_abs_im (Complex.log (riemannZeta z))
    simpa [Complex.log_re, Complex.log_im] using this
  have harg : |(riemannZeta z).arg| ≤ Real.pi := Complex.abs_arg_le_pi _
  linarith [Real.pi_lt_four]

/-- Holomorphic logarithm of `riemannZeta` on the upper quarter-plane `{z | 1/2 < z.re ∧ 0 < z.im}`,
defined by horizontal integration from `2 + i z.im`. -/
noncomputable def logZeta (z : ℂ) : ℂ :=
  Complex.log (riemannZeta (2 + (z.im : ℂ) * I)) -
    ∫ u in z.re..2, (deriv riemannZeta ((u : ℂ) + (z.im : ℂ) * I) /
      riemannZeta ((u : ℂ) + (z.im : ℂ) * I))

/-- `deriv riemannZeta / riemannZeta` is holomorphic on `{z | 1/2 < z.re ∧ 0 < z.im}` under RH. -/
lemma differentiableOn_logDerivZeta (rh : RiemannHypothesis) :
    DifferentiableOn ℂ (fun z => deriv riemannZeta z / riemannZeta z)
      {z : ℂ | (1 / 2 : ℝ) < z.re ∧ 0 < z.im} := by
  have hopen : IsOpen {z : ℂ | (1 / 2 : ℝ) < z.re ∧ 0 < z.im} :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hzeta_diff : DifferentiableOn ℂ riemannZeta {z : ℂ | (1 / 2 : ℝ) < z.re ∧ 0 < z.im} := by
    intro z hz
    have h1 : z ≠ 1 := fun h => by subst h; simp at hz
    exact (differentiableAt_riemannZeta h1).differentiableWithinAt
  have hderiv_diff : DifferentiableOn ℂ (deriv riemannZeta) {z : ℂ | (1 / 2 : ℝ) < z.re ∧ 0 < z.im} :=
    hzeta_diff.deriv hopen
  intro z hz
  have h1 : z ≠ 1 := fun h => by subst h; simp at hz
  exact (hderiv_diff z hz).div (hzeta_diff z hz) (BN3.riemannZeta_ne_zero_of_rh rh hz.1 h1)

set_option maxHeartbeats 600000 in
/-- `logZeta` has complex derivative `deriv ζ / ζ` on `{z | 1/2 < z.re ∧ 0 < z.im}` under RH. -/
theorem hasDerivAt_logZeta (rh : RiemannHypothesis) {z : ℂ} (hre : (1 / 2 : ℝ) < z.re)
    (him : 0 < z.im) :
    HasDerivAt logZeta (deriv riemannZeta z / riemannZeta z) z := by
  let φ : ℂ → ℂ := fun w => deriv riemannZeta w / riemannZeta w
  let U : Set ℂ := {w : ℂ | (1 / 2 : ℝ) < w.re ∧ 0 < w.im}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_const Complex.continuous_im)
  have hφ_diff : DifferentiableOn ℂ φ U := differentiableOn_logDerivZeta rh
  have hφ_cont : ContinuousOn φ U := hφ_diff.continuousOn
  set δ : ℝ := min (z.re - 1 / 2) z.im / 2
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hdiff_eq : ∀ w ∈ Metric.ball z δ,
      logZeta w - logZeta z =
        (∫ u in z.re..w.re, φ ((u : ℂ) + (z.im : ℂ) * I)) +
        I * (∫ v in z.im..w.im, φ ((w.re : ℂ) + (v : ℂ) * I)) := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    have hw_re : 1 / 2 < w.re := by
      have h1 : |w.re - z.re| ≤ ‖w - z‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
      rw [abs_le] at h1
      have : δ ≤ (z.re - 1 / 2) / 2 := by dsimp [δ]; linarith [min_le_left (z.re - 1 / 2) z.im]
      linarith
    have hw_im : 0 < w.im := by
      have h1 : |w.im - z.im| ≤ ‖w - z‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
      rw [abs_le] at h1
      have : δ ≤ z.im / 2 := by dsimp [δ]; linarith [min_le_right (z.re - 1 / 2) z.im]
      linarith
    have hrect_sub : Set.uIcc w.re 2 ×ℂ Set.uIcc z.im w.im ⊆ U := by
      rintro u ⟨hu1, hu2⟩
      constructor
      · have hmin : min w.re 2 ≤ u.re := (Set.mem_uIcc.mp hu1).elim (fun h => le_trans (min_le_left _ _) h.1)
          (fun h => le_trans (min_le_right _ _) h.1)
        exact lt_of_lt_of_le (lt_min hw_re (by norm_num)) hmin
      · have hmin : min z.im w.im ≤ u.im := (Set.mem_uIcc.mp hu2).elim (fun h => le_trans (min_le_left _ _) h.1)
          (fun h => le_trans (min_le_right _ _) h.1)
        exact lt_of_lt_of_le (lt_min him hw_im) hmin
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn φ
      ((w.re : ℂ) + (z.im : ℂ) * I) ((2 : ℂ) + (w.im : ℂ) * I) (by
        refine hφ_diff.mono ?_
        simpa [Complex.re_add_im] using hrect_sub)
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero, Complex.add_im,
      Complex.mul_im, zero_add, Complex.re_ofNat, Complex.im_ofNat, smul_eq_mul] at hrect
    -- Evaluate the right vertical edge `x = 2` by 1D FTC on `Complex.log (riemannZeta (2 + v * I))`.
    have hright : I * ∫ v in z.im..w.im, φ (2 + (v : ℂ) * I) =
        Complex.log (riemannZeta (2 + (w.im : ℂ) * I)) -
        Complex.log (riemannZeta (2 + (z.im : ℂ) * I)) := by
      have hderiv_v : ∀ v ∈ Set.uIcc z.im w.im,
          HasDerivAt (fun t : ℝ => Complex.log (riemannZeta (2 + (t : ℂ) * I)))
            (I * φ (2 + (v : ℂ) * I)) v := by
        intro v _
        have harg : HasDerivAt (fun t : ℝ => (2 : ℂ) + (t : ℂ) * I) I v := by
          have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) (1 * I) v :=
            (Complex.ofRealCLM.hasDerivAt (x := v)).mul_const I
          rw [one_mul] at h1
          exact h1.const_add (2 : ℂ)
        have hne1 : (2 : ℂ) + (v : ℂ) * I ≠ 1 := fun h => by
          have := congrArg Complex.re h; simp at this
        have hz_d : HasDerivAt riemannZeta (deriv riemannZeta (2 + (v : ℂ) * I)) (2 + (v : ℂ) * I) :=
          (differentiableAt_riemannZeta hne1).hasDerivAt
        have hcomp : HasDerivAt (fun t : ℝ => riemannZeta (2 + (t : ℂ) * I))
            (deriv riemannZeta (2 + (v : ℂ) * I) * I) v := hz_d.comp v harg
        have hslit : riemannZeta (2 + (v : ℂ) * I) ∈ Complex.slitPlane :=
          riemannZeta_mem_slitPlane_of_two_le_re (by simp)
        have hlog := (Complex.hasDerivAt_log hslit).comp v hcomp
        have heq : (riemannZeta (2 + (v : ℂ) * I))⁻¹ * (deriv riemannZeta (2 + (v : ℂ) * I) * I) =
            I * φ (2 + (v : ℂ) * I) := by dsimp [φ]; ring
        rw [heq] at hlog
        exact hlog
      have hint_v : IntervalIntegrable (fun v : ℝ => I * φ (2 + (v : ℂ) * I)) volume z.im w.im := by
        refine ContinuousOn.intervalIntegrable ?_
        refine continuousOn_const.mul (hφ_cont.comp (by fun_prop) fun v hv => ?_)
        exact hrect_sub ⟨by simp, by simp [hv]⟩
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_v hint_v
    have hint_bot1 : IntervalIntegrable (fun u : ℝ => φ ((u : ℂ) + (z.im : ℂ) * I)) volume z.re w.re := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hφ_cont.comp (by fun_prop) fun u hu => ?_
      have hu_re : 1 / 2 < u := by
        have hmin : min z.re w.re ≤ u := (Set.mem_uIcc.mp hu).elim (fun h => le_trans (min_le_left _ _) h.1)
          (fun h => le_trans (min_le_right _ _) h.1)
        exact lt_of_lt_of_le (lt_min hre hw_re) hmin
      exact ⟨by simp; linarith, by simp [him]⟩
    have hint_bot2 : IntervalIntegrable (fun u : ℝ => φ ((u : ℂ) + (z.im : ℂ) * I)) volume w.re 2 := by
      refine ContinuousOn.intervalIntegrable ?_
      refine hφ_cont.comp (by fun_prop) fun u hu => ?_
      exact hrect_sub ⟨by simp [hu], by simp⟩
    have hsplit : (∫ u in z.re..w.re, φ ((u : ℂ) + (z.im : ℂ) * I)) +
        (∫ u in w.re..2, φ ((u : ℂ) + (z.im : ℂ) * I)) =
        ∫ u in z.re..2, φ ((u : ℂ) + (z.im : ℂ) * I) :=
      intervalIntegral.integral_add_adjacent_intervals hint_bot1 hint_bot2
    dsimp [logZeta]
    linear_combination hrect - hright - hsplit
  -- Show `(logZeta w - logZeta z - φ z * (w - z)) = o(w - z)` using continuity of `φ` at `z`.
  rw [hasDerivAt_iff_isLittleO]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hφ_contAt : ContinuousAt φ z := hφ_cont.continuousAt (hU_open.mem_nhds ⟨hre, him⟩)
  rw [Metric.continuousAt_iff] at hφ_contAt
  obtain ⟨r, hr, hr_ball⟩ := hφ_contAt (c / 2) (half_pos hc)
  have hmin_pos : 0 < min δ (r / 2) := lt_min hδ (half_pos hr)
  filter_upwards [Metric.ball_mem_nhds z hmin_pos] with w hw
  have hw_δ : w ∈ Metric.ball z δ := Metric.ball_subset_ball (min_le_left _ _) hw
  have hw_r : ‖w - z‖ < r / 2 := by
    have := Metric.mem_ball.mp (Metric.ball_subset_ball (min_le_right _ _) hw)
    rwa [dist_eq_norm] at this
  rw [hdiff_eq w hw_δ]
  have hlin : φ z * (w - z) =
      (∫ _u in z.re..w.re, φ z) + I * (∫ _v in z.im..w.im, φ z) := by
    rw [intervalIntegral.integral_const, intervalIntegral.integral_const,
      Complex.real_smul, Complex.real_smul]
    have hwz : w - z = ((w.re - z.re : ℝ) : ℂ) + I * ((w.im - z.im : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [hwz]; ring
  rw [show ((∫ u in z.re..w.re, φ ((u : ℂ) + (z.im : ℂ) * I)) +
      I * (∫ v in z.im..w.im, φ ((w.re : ℂ) + (v : ℂ) * I))) - (w - z) • φ z =
      ((∫ u in z.re..w.re, (φ ((u : ℂ) + (z.im : ℂ) * I) - φ z)) +
       I * (∫ v in z.im..w.im, (φ ((w.re : ℂ) + (v : ℂ) * I) - φ z))) by
    rw [smul_eq_mul, mul_comm (w - z), hlin,
      intervalIntegral.integral_sub _ intervalIntegrable_const,
      intervalIntegral.integral_sub _ intervalIntegrable_const]
    · ring
    · refine ContinuousOn.intervalIntegrable ?_
      refine hφ_cont.comp (by fun_prop) fun v hv => ?_
      have hdist : ‖((w.re : ℂ) + (v : ℂ) * I) - z‖ < δ := by
        have hv_le : |v - z.im| ≤ |w.im - z.im| := by
          rcases Set.mem_uIcc.mp hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            rw [abs_le] <;> constructor <;> linarith [le_abs_self (w.im - z.im), neg_abs_le (w.im - z.im)]
        have hre_le : |w.re - z.re| ≤ ‖w - z‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
        have him_le : |w.im - z.im| ≤ ‖w - z‖ := by
          simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
        have hsq : ‖((w.re : ℂ) + (v : ℂ) * I) - z‖ ^ 2 ≤ ‖w - z‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
            Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
            Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add]
          have : (v - z.im) ^ 2 ≤ (w.im - z.im) ^ 2 := by
            rw [← sq_abs (v - z.im), ← sq_abs (w.im - z.im)]
            exact pow_le_pow_left₀ (abs_nonneg _) hv_le 2
          nlinarith
        have hle := le_of_sq_le_sq hsq (norm_nonneg _)
        exact lt_of_le_of_lt hle (by simpa [Metric.mem_ball, dist_eq_norm] using hw_δ)
      have h1 : |(w.re : ℝ) - z.re| ≤ ‖((w.re : ℂ) + (v : ℂ) * I) - z‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (((w.re : ℂ) + (v : ℂ) * I) - z)
      have h2 : |v - z.im| ≤ ‖((w.re : ℂ) + (v : ℂ) * I) - z‖ := by
        simpa [Complex.sub_im] using Complex.abs_im_le_norm (((w.re : ℂ) + (v : ℂ) * I) - z)
      rw [abs_le] at h1 h2
      have hδ1 : δ ≤ (z.re - 1 / 2) / 2 := by dsimp [δ]; linarith [min_le_left (z.re - 1 / 2) z.im]
      have hδ2 : δ ≤ z.im / 2 := by dsimp [δ]; linarith [min_le_right (z.re - 1 / 2) z.im]
      exact ⟨by simp; linarith, by simp; linarith⟩
    · refine ContinuousOn.intervalIntegrable ?_
      refine hφ_cont.comp (by fun_prop) fun u hu => ?_
      have hu_le : |u - z.re| ≤ |w.re - z.re| := by
        rcases Set.mem_uIcc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          rw [abs_le] <;> constructor <;> linarith [le_abs_self (w.re - z.re), neg_abs_le (w.re - z.re)]
      have hre_le : |w.re - z.re| ≤ ‖w - z‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
      have hδ1 : δ ≤ (z.re - 1 / 2) / 2 := by dsimp [δ]; linarith [min_le_left (z.re - 1 / 2) z.im]
      have hwd : ‖w - z‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw_δ
      rw [abs_le] at hu_le
      exact ⟨by simp; linarith, by simp [him]⟩]
  have hb1 : ‖∫ u in z.re..w.re, (φ ((u : ℂ) + (z.im : ℂ) * I) - φ z)‖ ≤ (c / 2) * |w.re - z.re| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun u hu => ?_
    have hu_le : |u - z.re| ≤ |w.re - z.re| := by
      rcases Set.mem_uIoc.mp hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [abs_le] <;> constructor <;> linarith [le_abs_self (w.re - z.re), neg_abs_le (w.re - z.re)]
    have hre_le : |w.re - z.re| ≤ ‖w - z‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
    have hdist : dist ((u : ℂ) + (z.im : ℂ) * I) z < r := by
      have heq : ((u : ℂ) + (z.im : ℂ) * I) - z = ((u - z.re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp
      rw [dist_eq_norm, heq, Complex.norm_real, Real.norm_eq_abs]
      linarith
    exact (by simpa [dist_eq_norm] using (hr_ball hdist).le)
  have hb2 : ‖∫ v in z.im..w.im, (φ ((w.re : ℂ) + (v : ℂ) * I) - φ z)‖ ≤ (c / 2) * |w.im - z.im| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
    have hv_le : |v - z.im| ≤ |w.im - z.im| := by
      rcases Set.mem_uIoc.mp hv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rw [abs_le] <;> constructor <;> linarith [le_abs_self (w.im - z.im), neg_abs_le (w.im - z.im)]
    have hre_le : |w.re - z.re| ≤ ‖w - z‖ := by
      simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
    have him_le : |w.im - z.im| ≤ ‖w - z‖ := by
      simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
    have hdist : dist ((w.re : ℂ) + (v : ℂ) * I) z < r := by
      rw [dist_eq_norm]
      have htri : ‖((w.re : ℂ) + (v : ℂ) * I) - z‖ ≤ |w.re - z.re| + |v - z.im| := by
        have := Complex.norm_le_abs_re_add_abs_im (((w.re : ℂ) + (v : ℂ) * I) - z)
        simpa using this
      linarith
    exact (by simpa [dist_eq_norm] using (hr_ball hdist).le)
  have hre_le : |w.re - z.re| ≤ ‖w - z‖ := by
    simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
  have him_le : |w.im - z.im| ≤ ‖w - z‖ := by
    simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
  calc ‖(∫ u in z.re..w.re, (φ ((u : ℂ) + (z.im : ℂ) * I) - φ z)) +
        I * (∫ v in z.im..w.im, (φ ((w.re : ℂ) + (v : ℂ) * I) - φ z))‖
      ≤ ‖∫ u in z.re..w.re, (φ ((u : ℂ) + (z.im : ℂ) * I) - φ z)‖ +
        ‖I * (∫ v in z.im..w.im, (φ ((w.re : ℂ) + (v : ℂ) * I) - φ z))‖ := norm_add_le _ _
    _ = ‖∫ u in z.re..w.re, (φ ((u : ℂ) + (z.im : ℂ) * I) - φ z)‖ +
        ‖∫ v in z.im..w.im, (φ ((w.re : ℂ) + (v : ℂ) * I) - φ z)‖ := by
        rw [norm_mul, Complex.norm_I, one_mul]
    _ ≤ (c / 2) * |w.re - z.re| + (c / 2) * |w.im - z.im| := add_le_add hb1 hb2
    _ ≤ (c / 2) * ‖w - z‖ + (c / 2) * ‖w - z‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hre_le (by positivity))
          (mul_le_mul_of_nonneg_left him_le (by positivity))
    _ = c * ‖w - z‖ := by ring

/-- `exp (logZeta z) = riemannZeta z` on `{z | 1/2 < z.re ∧ 0 < z.im}` under RH. -/
theorem exp_logZeta_eq (rh : RiemannHypothesis) {z : ℂ} (hre : (1 / 2 : ℝ) < z.re)
    (him : 0 < z.im) : Complex.exp (logZeta z) = riemannZeta z := by
  let G : ℂ → ℂ := fun w => riemannZeta w * Complex.exp (-logZeta w)
  have hG_deriv : ∀ w : ℂ, (1 / 2 : ℝ) < w.re → 0 < w.im → HasDerivAt G 0 w := by
    intro w hw1 hw2
    have h1 : w ≠ 1 := fun h => by subst h; simp at hw2
    have hne : riemannZeta w ≠ 0 := BN3.riemannZeta_ne_zero_of_rh rh hw1 h1
    have hd1 : HasDerivAt riemannZeta (deriv riemannZeta w) w :=
      (differentiableAt_riemannZeta h1).hasDerivAt
    have hd2 : HasDerivAt (fun u => Complex.exp (-logZeta u))
        (Complex.exp (-logZeta w) * -(deriv riemannZeta w / riemannZeta w)) w :=
      (hasDerivAt_logZeta rh hw1 hw2).neg.cexp
    have hmul := hd1.mul hd2
    have hzero : deriv riemannZeta w * Complex.exp (-logZeta w) +
        riemannZeta w * (Complex.exp (-logZeta w) * -(deriv riemannZeta w / riemannZeta w)) = 0 := by
      field_simp [hne]; ring
    rwa [hzero] at hmul
  -- Integrate `0` along the straight line `t ↦ (2 + I) + t * (z - (2 + I))` for `t ∈ [0, 1]`.
  set z₀ : ℂ := 2 + I
  have hline_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun u : ℝ => G (z₀ + (u : ℂ) * (z - z₀))) 0 t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hre_t : 1 / 2 < (z₀ + (t : ℂ) * (z - z₀)).re := by
      simp only [z₀, Complex.add_re, Complex.re_ofNat, Complex.I_re, add_zero, Complex.mul_re,
        Complex.ofReal_re, Complex.sub_re, Complex.ofReal_im, zero_mul, sub_zero]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · norm_num
      · nlinarith [ht.2]
    have him_t : 0 < (z₀ + (t : ℂ) * (z - z₀)).im := by
      simp only [z₀, Complex.add_im, Complex.im_ofNat, Complex.I_im, zero_add, Complex.mul_im,
        Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, zero_mul, add_zero]
      rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · norm_num
      · nlinarith [ht.2]
    have harg : HasDerivAt (fun u : ℝ => z₀ + (u : ℂ) * (z - z₀)) (z - z₀) t := by
      have h1 : HasDerivAt (fun u : ℝ => (u : ℂ) * (z - z₀)) (1 * (z - z₀)) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const (z - z₀)
      rw [one_mul] at h1
      exact h1.const_add z₀
    have hc := (hG_deriv _ hre_t him_t).comp t harg
    rw [zero_mul] at hc
    exact hc
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hline_deriv intervalIntegrable_const
  simp only [intervalIntegral.integral_zero, Complex.ofReal_one, one_mul, add_sub_cancel,
    Complex.ofReal_zero, zero_mul, add_zero] at hftc
  have hG_const : G z = G z₀ := sub_eq_zero.mp hftc.symm
  have hG2 : G z₀ = 1 := by
    dsimp [G, logZeta, z₀]
    simp only [add_zero, zero_add, Complex.ofReal_one, one_mul,
      intervalIntegral.integral_same, sub_zero, Complex.exp_neg]
    have hne : riemannZeta (2 + I) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by simp)
    rw [Complex.exp_log hne, mul_inv_cancel₀ hne]
  rw [hG2] at hG_const
  dsimp [G] at hG_const
  rw [Complex.exp_neg] at hG_const
  have hexp_ne : Complex.exp (logZeta z) ≠ 0 := Complex.exp_ne_zero _
  calc Complex.exp (logZeta z)
      = 1 * Complex.exp (logZeta z) := (one_mul _).symm
    _ = riemannZeta z * (Complex.exp (logZeta z))⁻¹ * Complex.exp (logZeta z) := by rw [← hG_const]
    _ = riemannZeta z := by rw [mul_assoc, inv_mul_cancel₀ hexp_ne, mul_one]

/-- On `Re(z) ≥ 2, Im(z) > 0`, `logZeta z = Complex.log (riemannZeta z)`, hence `‖logZeta z‖ ≤ 6`. -/
theorem norm_logZeta_le_six_of_two_le_re (rh : RiemannHypothesis) {z : ℂ} (hre : 2 ≤ z.re)
    (him : 0 < z.im) : ‖logZeta z‖ ≤ 6 := by
  have heq : logZeta z = Complex.log (riemannZeta z) := by
    dsimp [logZeta]
    have hderiv_u : ∀ u ∈ Set.uIcc z.re 2,
        HasDerivAt (fun t : ℝ => Complex.log (riemannZeta ((t : ℂ) + (z.im : ℂ) * I)))
          (deriv riemannZeta ((u : ℂ) + (z.im : ℂ) * I) /
            riemannZeta ((u : ℂ) + (z.im : ℂ) * I)) u := by
      intro u hu
      have hu2 : 2 ≤ u := by
        rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      have harg : HasDerivAt (fun t : ℝ => (t : ℂ) + (z.im : ℂ) * I) 1 u := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := u)).add_const ((z.im : ℂ) * I)
      have hne1 : (u : ℂ) + (z.im : ℂ) * I ≠ 1 := fun h => by
        have := congrArg Complex.re h; simp at this; linarith
      have hcomp : HasDerivAt (fun t : ℝ => riemannZeta ((t : ℂ) + (z.im : ℂ) * I))
          (deriv riemannZeta ((u : ℂ) + (z.im : ℂ) * I) * 1) u :=
        (differentiableAt_riemannZeta hne1).hasDerivAt.comp u harg
      have hslit : riemannZeta ((u : ℂ) + (z.im : ℂ) * I) ∈ Complex.slitPlane :=
        riemannZeta_mem_slitPlane_of_two_le_re (by simp [hu2])
      have hlog := (Complex.hasDerivAt_log hslit).comp u hcomp
      have heq : (riemannZeta ((u : ℂ) + (z.im : ℂ) * I))⁻¹ *
          (deriv riemannZeta ((u : ℂ) + (z.im : ℂ) * I) * 1) =
          deriv riemannZeta ((u : ℂ) + (z.im : ℂ) * I) /
          riemannZeta ((u : ℂ) + (z.im : ℂ) * I) := by ring
      rw [heq] at hlog
      exact hlog
    have hint : IntervalIntegrable
        (fun u : ℝ => deriv riemannZeta ((u : ℂ) + (z.im : ℂ) * I) /
          riemannZeta ((u : ℂ) + (z.im : ℂ) * I)) volume z.re 2 := by
      refine ContinuousOn.intervalIntegrable ?_
      refine (differentiableOn_logDerivZeta rh).continuousOn.comp (by fun_prop) fun u hu => ?_
      have hu2 : 2 ≤ u := by
        rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
      exact ⟨by simp; linarith, by simp [him]⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hint, Complex.re_add_im]
    have h2eq : ((2 : ℝ) : ℂ) + (z.im : ℂ) * I = 2 + (z.im : ℂ) * I := by norm_num
    rw [h2eq]
    ring
  rw [heq]
  exact norm_log_zeta_le_six_of_two_le_re hre

set_option maxHeartbeats 800000 in
/-- Under RH, Titchmarsh Theorem 14.2 gives `‖logZeta z‖ ≤ η * log (2 + z.im) + C`
for `1/2 + δ ≤ z.re ≤ 2` and `4 ≤ z.im`. -/
theorem norm_logZeta_le_of_rh (rh : RiemannHypothesis) {δ η : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hη : 0 < η) :
    ∃ C > 0, ∀ z : ℂ, 1 / 2 + δ ≤ z.re → z.re ≤ 2 → 4 ≤ z.im →
      ‖logZeta z‖ ≤ η * Real.log (2 + z.im) + C := by
  set r₁ : ℝ := 1
  set r₂ : ℝ := 5 / 2 - δ
  set r₃ : ℝ := 5 / 2 - δ / 2
  set R : ℝ := 5 / 2 - δ / 4
  have hr₁ : 0 < r₁ := by positivity
  have h12 : r₁ < r₂ := by dsimp [r₁, r₂]; linarith
  have h23 : r₂ < r₃ := by dsimp [r₂, r₃]; linarith
  have h3R : r₃ < R := by dsimp [r₃, R]; linarith
  set α : ℝ := Real.log (r₂ / r₁) / Real.log (r₃ / r₁)
  have hα_pos : 0 < α := div_pos (Real.log_pos ((one_lt_div hr₁).mpr h12))
    (Real.log_pos ((one_lt_div hr₁).mpr (lt_trans h12 h23)))
  have hα_lt1 : α < 1 := by
    rw [div_lt_one (Real.log_pos ((one_lt_div hr₁).mpr (lt_trans h12 h23)))]
    exact Real.log_lt_log (div_pos (lt_trans hr₁ h12) hr₁) (div_lt_div_of_pos_right h23 hr₁)
  -- Constants for Borel-Caratheodory on `D(3 + i t, R)`
  set K : ℝ := 2 * r₃ / (R - r₃)
  have hK_pos : 0 < K := div_pos (by linarith) (sub_pos.mpr h3R)
  set A₁ : ℝ := K + 1
  set A₂ : ℝ := K * (Real.log 48 + 6) + 7
  have hA₁_pos : 0 < A₁ := by positivity
  have hA₂_pos : 0 < A₂ := by
    have : 0 ≤ Real.log 48 := Real.log_nonneg (by norm_num)
    positivity
  -- Use Young's inequality / elementary `u^α ≤ ε u + C` for `0 < α < 1`:
  -- For `x ≥ 1`, `(6^(1-α) * (A₁ * x + A₂)^α) ≤ η * x + C`.
  set B₀ : ℝ := (6 : ℝ) ^ (1 - α) * (A₁ + A₂) ^ α
  have hB₀_pos : 0 < B₀ := by positivity
  -- Since `α < 1`, for `u ≥ 1`, `u^α = u * u^(α - 1)`: if `u ≥ (B₀ / η)^(1 / (1 - α))`, then `B₀ * u^α ≤ η * u`.
  set U₀ : ℝ := max 1 ((B₀ / η) ^ (1 / (1 - α)))
  set C : ℝ := max 1 (B₀ * U₀ ^ α)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun z hre1 hre2 him => ?_⟩
  set t : ℝ := z.im
  set z₀ : ℂ := (3 : ℂ) + (t : ℂ) * I
  have hball_U : ∀ w ∈ Metric.closedBall z₀ R, (1 / 2 : ℝ) < w.re ∧ 0 < w.im := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hre_w : |w.re - 3| ≤ R := by
      have := Complex.abs_re_le_norm (w - z₀)
      simpa [z₀] using this.trans hw
    have him_w : |w.im - t| ≤ R := by
      have := Complex.abs_im_le_norm (w - z₀)
      simpa [z₀] using this.trans hw
    rw [abs_le] at hre_w him_w
    dsimp [R] at hre_w him_w
    exact ⟨by linarith, by linarith⟩
  have hlog_diff : DifferentiableOn ℂ logZeta (Metric.closedBall z₀ R) := fun w hw =>
    (hasDerivAt_logZeta rh (hball_U w hw).1 (hball_U w hw).2).differentiableAt.differentiableWithinAt
  have hre_bound : ∀ w ∈ Metric.closedBall z₀ R,
      (logZeta w).re ≤ Real.log (48 * (2 + t)) := by
    intro w hw
    have hU := hball_U w hw
    have hexp := exp_logZeta_eq rh hU.1 hU.2
    have hnorm_exp : Real.exp (logZeta w).re = ‖riemannZeta w‖ := by
      rw [← hexp, Complex.norm_exp]
    have hne0 : riemannZeta w ≠ 0 := by
      rw [← hexp]; exact Complex.exp_ne_zero _
    have hlog_eq : (logZeta w).re = Real.log ‖riemannZeta w‖ := by
      rw [← hnorm_exp, Real.log_exp]
    rw [hlog_eq]
    have hw_re14 : (1 / 4 : ℝ) ≤ w.re := by linarith [hU.1]
    have hw_im1 : (1 : ℝ) ≤ w.im := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have him_w : |w.im - t| ≤ R := by
        have := Complex.abs_im_le_norm (w - z₀)
        simpa [z₀] using this.trans hw
      rw [abs_le] at him_w
      dsimp [R] at him_w
      linarith
    have hw_sub1 : (1 / 2 : ℝ) ≤ ‖w - 1‖ := by
      have := Complex.abs_im_le_norm (w - 1)
      simp only [Complex.sub_im, Complex.one_im, sub_zero] at this
      linarith [le_abs_self w.im]
    have hzeta_le := BN2.norm_riemannZeta_le_six_mul_norm hw_re14 hw_sub1
    have hw_norm : ‖w‖ ≤ 8 * (2 + t) := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hw
      have htri : ‖w‖ ≤ ‖w - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (w - z₀) z₀
      have hz0_norm : ‖z₀‖ ≤ 3 + t := by
        have := Complex.norm_le_abs_re_add_abs_im z₀
        simp only [z₀, Complex.add_re, Complex.re_ofNat, Complex.mul_re, Complex.ofReal_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, add_zero,
          Complex.add_im, Complex.im_ofNat, Complex.mul_im, zero_add] at this
        rw [abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by linarith : 0 < t)] at this
        exact this
      dsimp [R] at hw
      linarith
    have h6w : ‖riemannZeta w‖ ≤ 48 * (2 + t) := by linarith
    exact Real.log_le_log (norm_pos_iff.mpr hne0) h6w
  have hz0_le6 : ‖logZeta z₀‖ ≤ 6 :=
    norm_logZeta_le_six_of_two_le_re rh (by simp [z₀]; norm_num) (by simp [z₀]; linarith)
  have hM3_bound : ∀ w, ‖w - z₀‖ = r₃ → ‖logZeta w‖ ≤ A₁ * Real.log (2 + t) + A₂ := by
    intro w hw
    have hw_cl : w ∈ Metric.closedBall z₀ r₃ := by rw [Metric.mem_closedBall, dist_eq_norm, hw]
    have hbc := borel_caratheodory (by linarith : 0 < r₃) h3R hlog_diff hre_bound w hw_cl
    have htri : ‖logZeta w‖ ≤ ‖logZeta w - logZeta z₀‖ + ‖logZeta z₀‖ := by
      simpa using norm_add_le (logZeta w - logZeta z₀) (logZeta z₀)
    have hre_z0 : -(logZeta z₀).re ≤ 6 := by
      have := Complex.abs_re_le_norm (logZeta z₀)
      rw [abs_le] at this
      linarith
    have hlog_split : Real.log (48 * (2 + t)) = Real.log 48 + Real.log (2 + t) :=
      Real.log_mul (by norm_num) (by linarith)
    rw [hlog_split] at hbc
    have hlog_pos : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
    have hK_eq : 2 * r₃ / (R - r₃) = K := rfl
    rw [hK_eq] at hbc
    dsimp [A₁, A₂]
    nlinarith
  have hM1_bound : ∀ w, ‖w - z₀‖ = r₁ → ‖logZeta w‖ ≤ 6 := by
    intro w hw
    have hre_w : |w.re - 3| ≤ 1 := by
      have := Complex.abs_re_le_norm (w - z₀)
      simpa [z₀, r₁] using this.trans hw.le
    have him_w : |w.im - t| ≤ 1 := by
      have := Complex.abs_im_le_norm (w - z₀)
      simpa [z₀, r₁] using this.trans hw.le
    rw [abs_le] at hre_w him_w
    exact norm_logZeta_le_six_of_two_le_re rh (by linarith) (by linarith)
  set M₃ : ℝ := A₁ * Real.log (2 + t) + A₂
  have hM₃_ge1 : 1 ≤ M₃ := by
    have : 0 ≤ Real.log (2 + t) := Real.log_nonneg (by linarith)
    dsimp [M₃, A₁, A₂]
    have : 0 ≤ Real.log 48 := Real.log_nonneg (by norm_num)
    nlinarith
  have hz_in : z ∈ Metric.closedBall z₀ r₂ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    have hsub : z - z₀ = ((z.re - 3 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [z₀, t]
    rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
    dsimp [r₂]; linarith
  have h3c := hadamard_three_circles hr₁ h12 h23 (by norm_num : (1 : ℝ) ≤ 6) hM₃_ge1
    (hlog_diff.mono (Metric.closedBall_subset_closedBall h3R.le)) hM1_bound hM3_bound z hz_in
  -- Now bound `6^(1-α) * M₃^α ≤ η * log(2 + t) + C`.
  set L : ℝ := Real.log (2 + t)
  have hL_ge1 : 1 ≤ L := by
    have h6 : Real.exp 1 ≤ 2 + t := by
      have := Real.exp_one_lt_d9
      linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (2 + t) := Real.log_le_log (Real.exp_pos 1) h6
  have hM3_le : M₃ ≤ (A₁ + A₂) * L := by
    dsimp [M₃]; nlinarith
  have hprod_le : (6 : ℝ) ^ (1 - α) * M₃ ^ α ≤ B₀ * L ^ α := by
    calc (6 : ℝ) ^ (1 - α) * M₃ ^ α
        ≤ (6 : ℝ) ^ (1 - α) * ((A₁ + A₂) * L) ^ α := by
          gcongr
      _ = (6 : ℝ) ^ (1 - α) * ((A₁ + A₂) ^ α * L ^ α) := by
          rw [Real.mul_rpow (by positivity) (by linarith)]
      _ = B₀ * L ^ α := by dsimp [B₀]; ring
  have hfinal : B₀ * L ^ α ≤ η * L + C := by
    rcases le_or_gt L U₀ with hle | hgt
    · have : B₀ * L ^ α ≤ B₀ * U₀ ^ α := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) hle hα_pos.le) hB₀_pos.le
      have hC : B₀ * U₀ ^ α ≤ C := le_max_right _ _
      nlinarith
    · have h1ma : 0 < 1 - α := sub_pos.mpr hα_lt1
      have hL_gt : (B₀ / η) ^ (1 / (1 - α)) ≤ L := le_trans (le_max_right _ _) hgt.le
      have hpow : B₀ / η ≤ L ^ (1 - α) := by
        have := Real.rpow_le_rpow (by positivity) hL_gt h1ma.le
        rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel h1ma.ne', Real.rpow_one] at this
      have hmul : B₀ ≤ η * L ^ (1 - α) := by
        have := (div_le_iff₀ hη).mp hpow
        linarith
      have hstep : B₀ * L ^ α ≤ η * L := by
        calc B₀ * L ^ α ≤ (η * L ^ (1 - α)) * L ^ α :=
              mul_le_mul_of_nonneg_right hmul (by positivity)
          _ = η * (L ^ (1 - α) * L ^ α) := by ring
          _ = η * L := by
              rw [← Real.rpow_add (by linarith), sub_add_cancel, Real.rpow_one]
      have hC_pos : 0 ≤ C := le_trans zero_le_one (le_max_left _ _)
      linarith
  exact h3c.trans (hprod_le.trans hfinal)

/-- Under RH, for every `δ ∈ (0, 1/4)` and `η > 0`, `‖invZeta z‖ ≤ C * (2 + |z.im|)^η`
for all `z` with `1/2 + δ ≤ z.re`. -/
theorem norm_invZeta_le_rpow (rh : RiemannHypothesis) {δ η : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hη : 0 < η) :
    ∃ C > 0, ∀ z : ℂ, 1 / 2 + δ ≤ z.re → ‖invZeta z‖ ≤ C * (2 + |z.im|) ^ η := by
  obtain ⟨C₁, hC₁, hlog⟩ := norm_logZeta_le_of_rh rh hδ0 hδ1 hη
  -- Compact bound on `[1/2 + δ, 2] × [-4, 4]`.
  let K : Set ℂ := Set.Icc (1 / 2 + δ) 2 ×ℂ Set.Icc (-4 : ℝ) 4
  have hK_comp : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_sub : K ⊆ {z : ℂ | (1 / 2 : ℝ) < z.re} := fun z hz => by
    change (1 / 2 : ℝ) < z.re
    have : 1 / 2 + δ ≤ z.re := hz.1.1; linarith
  have hK_cont : ContinuousOn invZeta K := (differentiableOn_invZeta rh).continuousOn.mono hK_sub
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hK_cont
  set C : ℝ := max (max 4 (max M 1)) (Real.exp C₁)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) (le_max_left _ _))
  refine ⟨C, hC_pos, fun z hre => ?_⟩
  have hrpow_ge1 : (1 : ℝ) ≤ (2 + |z.im|) ^ η :=
    Real.one_le_rpow (by linarith [abs_nonneg z.im]) hη.le
  rcases le_or_gt 2 z.re with hre2 | hre2
  · have hne1 : z ≠ 1 := fun h => by subst h; simp at hre2
    rw [invZeta_of_ne_one hne1, norm_inv]
    have h4 : ‖riemannZeta z‖⁻¹ ≤ 4 := by
      have hge := norm_zeta_ge_quarter_of_two_le_re hre2
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
    have h4C : (4 : ℝ) ≤ C := le_trans (le_max_left _ _) (le_max_left _ _)
    nlinarith
  · rcases le_or_gt |z.im| 4 with him4 | him4
    · have hzK : z ∈ K := ⟨⟨hre, hre2.le⟩, abs_le.mp him4⟩
      have hle : ‖invZeta z‖ ≤ M := hM z hzK
      have hMC : M ≤ C := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)
      nlinarith
    · -- Reduce `z.im < -4` to `z.im > 4` via complex conjugation.
      have hpos_case : ∀ w : ℂ, 1 / 2 + δ ≤ w.re → w.re ≤ 2 → 4 ≤ w.im →
          ‖invZeta w‖ ≤ Real.exp C₁ * (2 + w.im) ^ η := by
        intro w hw1 hw2 hw4
        have hw_ne1 : w ≠ 1 := fun h => by subst h; simp at hw4; linarith
        have hexp := exp_logZeta_eq rh (z := w) (by linarith) (by linarith)
        rw [invZeta_of_ne_one hw_ne1, ← hexp, norm_inv, Complex.norm_exp, ← Real.exp_neg]
        have hbl := hlog w hw1 hw2 hw4
        have hneg_re : -(logZeta w).re ≤ ‖logZeta w‖ := by
          have := Complex.abs_re_le_norm (logZeta w)
          rw [abs_le] at this; linarith
        have hexp_le : Real.exp (-(logZeta w).re) ≤ Real.exp (η * Real.log (2 + w.im) + C₁) :=
          Real.exp_le_exp.mpr (hneg_re.trans hbl)
        have heq : Real.exp (η * Real.log (2 + w.im) + C₁) = Real.exp C₁ * (2 + w.im) ^ η := by
          rw [Real.exp_add, mul_comm η, Real.rpow_def_of_pos (by linarith), mul_comm]
        rwa [heq] at hexp_le
      have hC1C : Real.exp C₁ ≤ C := le_max_right _ _
      rcases le_or_gt 0 z.im with him0 | him0
      · rw [abs_of_nonneg him0] at him4 ⊢
        exact (hpos_case z hre hre2.le him4.le).trans
          (mul_le_mul_of_nonneg_right hC1C (by positivity))
      · have habs : |z.im| = -z.im := abs_of_neg him0
        rw [habs] at him4 ⊢
        have hconj := hpos_case (starRingEnd ℂ z) (by simpa using hre) (by simpa using hre2.le)
          (by simpa using him4.le)
        rw [invZeta_conj, Complex.norm_conj] at hconj
        simp only [Complex.conj_im] at hconj
        exact hconj.trans (mul_le_mul_of_nonneg_right hC1C (by positivity))


end BN4

namespace BN5
open MeasureTheory Set Filter Complex ArithmeticFunction FourierTransform
open scoped Topology

/-- Riesz-weighted Möbius Dirichlet polynomial. -/
noncomputable def rieszMoebiusSum (N : ℕ) (s : ℂ) : ℂ :=
  ∑ i : Fin N,
    (moebius (i.val + 1) : ℂ) * (1 - ((((i.val : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ)) /
      ((i.val + 1 : ℕ) : ℂ) ^ s

/-- Exponential Laplace integral `∫_0^∞ exp (-a * t) dt = 1 / a` for `0 < a.re`. -/
lemma integral_Ioi_cexp_neg_mul {a : ℂ} (ha : 0 < a.re) :
    ∫ t in Ioi (0 : ℝ), Complex.exp (-a * (t : ℂ)) = 1 / a := by
  have ha_ne : a ≠ 0 := fun h => by rw [h, Complex.zero_re] at ha; linarith
  have hint_real : IntegrableOn (fun t : ℝ => Real.exp (-a.re * t)) (Ioi (0 : ℝ)) :=
    integrableOn_exp_mul_Ioi (by linarith) 0
  have hint : IntegrableOn (fun t : ℝ => Complex.exp (-a * (t : ℂ))) (Ioi (0 : ℝ)) := by
    refine hint_real.mono' (by fun_prop : Continuous fun t : ℝ => Complex.exp (-a * (t : ℂ))).aestronglyMeasurable.restrict ?_
    filter_upwards with t
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  have hd : ∀ t ∈ Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ => -Complex.exp (-a * (u : ℂ)) / a)
        (Complex.exp (-a * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun u : ℝ => -a * (u : ℂ)) (-a) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-a)
    have h2 : HasDerivAt (fun u : ℝ => Complex.exp (-a * (u : ℂ)))
        (Complex.exp (-a * (t : ℂ)) * (-a)) t := h1.cexp
    have h3 : HasDerivAt (fun u : ℝ => -Complex.exp (-a * (u : ℂ)) / a)
        (-(Complex.exp (-a * (t : ℂ)) * (-a)) / a) t := (h2.neg).div_const a
    convert h3 using 1
    field_simp [ha_ne]
  have ht : Tendsto (fun u : ℝ => -Complex.exp (-a * (u : ℂ)) / a) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun u : ℝ => ‖-Complex.exp (-a * (u : ℂ)) / a‖) =
        fun u : ℝ => Real.exp (-a.re * u) / ‖a‖ := by
      ext u
      rw [norm_div, norm_neg, Complex.norm_exp]
      simp [Complex.mul_re]
    rw [hnorm]
    have hexp : Tendsto (fun u : ℝ => Real.exp (-a.re * u)) atTop (nhds 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
    simpa using hexp.div_const ‖a‖
  have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint ht
  simpa [neg_div, neg_neg] using hres

/-- Riesz-Perron kernel identity via Fourier inversion on `1_{[0, ∞)}(t) (e^{-2t} - e^{-3t})`. -/
theorem riesz_perron_kernel {y : ℝ} (hy : 0 < y) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, (y : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) /
        (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I)) =
      if 1 ≤ y then (1 - (y : ℂ)⁻¹) else 0 := by
  let φ : ℝ → ℂ := fun t =>
    if 0 ≤ t then ((Real.exp (-2 * t) - Real.exp (-3 * t) : ℝ) : ℂ) else 0
  have hφ_cont : Continuous φ := by
    exact Continuous.if_le (by fun_prop) continuous_const
      continuous_const continuous_id fun t ht => by rw [← ht]; simp
  have hφ_int : Integrable φ volume := by
    have hpos : IntegrableOn φ (Ioi (0 : ℝ)) := by
      have hdom : IntegrableOn (fun t : ℝ => 2 * Real.exp (-2 * t)) (Ioi (0 : ℝ)) :=
        (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul 2
      refine hdom.mono' hφ_cont.aestronglyMeasurable.restrict ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      dsimp [φ]
      rw [if_pos ht.le, Complex.norm_real, Real.norm_eq_abs]
      have h3le2 : Real.exp (-3 * t) ≤ Real.exp (-2 * t) := Real.exp_le_exp.mpr (by linarith)
      rw [abs_of_nonneg (sub_nonneg.mpr h3le2)]
      linarith [Real.exp_pos (-3 * t)]
    have hneg : IntegrableOn φ (Iic (0 : ℝ)) := by
      have hzero : IntegrableOn (fun _ : ℝ => (0 : ℂ)) (Iic (0 : ℝ)) := integrableOn_zero
      refine hzero.congr_fun (fun t (ht : t ≤ 0) => ?_) measurableSet_Iic
      dsimp [φ]
      rcases eq_or_lt_of_le ht with rfl | hlt
      · simp
      · rw [if_neg (not_le.mpr hlt)]
    rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
    exact hneg.union hpos
  have hFφ : ∀ ξ : ℝ, 𝓕 φ ξ =
      1 / (((2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I) *
           ((3 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I)) := by
    intro ξ
    rw [Real.fourier_eq']
    have hsplit : ∫ t : ℝ, Complex.exp (((-2 * Real.pi * inner ℝ t ξ : ℝ) : ℂ) * I) • φ t =
        (∫ t in Iic (0 : ℝ), Complex.exp (((-2 * Real.pi * inner ℝ t ξ : ℝ) : ℂ) * I) • φ t) +
        (∫ t in Ioi (0 : ℝ), Complex.exp (((-2 * Real.pi * inner ℝ t ξ : ℝ) : ℂ) * I) • φ t) := by
      have hint_all : Integrable (fun t : ℝ =>
          Complex.exp (((-2 * Real.pi * inner ℝ t ξ : ℝ) : ℂ) * I) • φ t) volume := by
        refine hφ_int.norm.mono' ?_ (ae_of_all _ fun t => ?_)
        · exact ((by fun_prop : Continuous fun t : ℝ =>
            Complex.exp (((-2 * Real.pi * inner ℝ t ξ : ℝ) : ℂ) * I)).mul hφ_cont).aestronglyMeasurable
        · rw [smul_eq_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
      exact setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn
    rw [hsplit]
    have hIic0 : ∫ t in Iic (0 : ℝ), Complex.exp (((-2 * Real.pi * inner ℝ t ξ : ℝ) : ℂ) * I) • φ t = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun t (ht : t ≤ 0) => ?_
      dsimp [φ]
      rcases eq_or_lt_of_le ht with rfl | hlt
      · simp
      · rw [if_neg (not_le.mpr hlt)]; simp
    rw [hIic0, zero_add]
    set a₂ : ℂ := (2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I
    set a₃ : ℂ := (3 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I
    have ha₂_re : 0 < a₂.re := by simp [a₂]
    have ha₃_re : 0 < a₃.re := by simp [a₃]
    have ha₂_ne : a₂ ≠ 0 := fun h => by rw [h, Complex.zero_re] at ha₂_re; linarith
    have ha₃_ne : a₃ ≠ 0 := fun h => by rw [h, Complex.zero_re] at ha₃_re; linarith
    have hcongr : ∫ t in Ioi (0 : ℝ), Complex.exp (((-2 * Real.pi * inner ℝ t ξ : ℝ) : ℂ) * I) • φ t =
        ∫ t in Ioi (0 : ℝ), (Complex.exp (-a₂ * (t : ℂ)) - Complex.exp (-a₃ * (t : ℂ))) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
      dsimp [φ]
      rw [if_pos ht.le]
      simp only [Complex.ofReal_sub, Complex.ofReal_exp, mul_sub, ← Complex.exp_add, conj_trivial]
      congr 2 <;> (dsimp [a₂, a₃]; push_cast; ring)
    have hint₂ : IntegrableOn (fun t : ℝ => Complex.exp (-a₂ * (t : ℂ))) (Ioi (0 : ℝ)) := by
      refine (integrableOn_exp_mul_Ioi (by linarith : -a₂.re < 0) 0).mono'
        (by fun_prop : Continuous fun t : ℝ => Complex.exp (-a₂ * (t : ℂ))).aestronglyMeasurable.restrict ?_
      filter_upwards with t; rw [Complex.norm_exp]; simp [Complex.mul_re]
    have hint₃ : IntegrableOn (fun t : ℝ => Complex.exp (-a₃ * (t : ℂ))) (Ioi (0 : ℝ)) := by
      refine (integrableOn_exp_mul_Ioi (by linarith : -a₃.re < 0) 0).mono'
        (by fun_prop : Continuous fun t : ℝ => Complex.exp (-a₃ * (t : ℂ))).aestronglyMeasurable.restrict ?_
      filter_upwards with t; rw [Complex.norm_exp]; simp [Complex.mul_re]
    rw [hcongr, integral_sub hint₂ hint₃, integral_Ioi_cexp_neg_mul ha₂_re,
      integral_Ioi_cexp_neg_mul ha₃_re]
    have hsub : a₃ - a₂ = 1 := by dsimp [a₂, a₃]; ring
    field_simp [ha₂_ne, ha₃_ne]
    rw [hsub]
  have hFφ_int : Integrable (𝓕 φ) volume := by
    have hinv_sq : Integrable (fun ξ : ℝ => (1 + (2 * Real.pi * ξ) ^ 2)⁻¹) volume := by
      have h1 : Integrable (fun u : ℝ => (1 + u ^ 2)⁻¹) volume := integrable_inv_one_add_sq
      exact h1.comp_mul_left' (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have hcont : Continuous (𝓕 φ) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by fun_prop : Continuous fun p : ℝ × ℝ => (innerₗ ℝ) p.1 p.2) hφ_int
    refine hinv_sq.mono' hcont.aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
    rw [hFφ ξ, norm_div, norm_one, norm_mul, one_div]
    have hge1 : 1 + (2 * Real.pi * ξ) ^ 2 ≤
        ‖(2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I‖ *
        ‖(3 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I‖ := by
      have hsq2 : ‖(2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I‖ ^ 2 = 4 + (2 * Real.pi * ξ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      have hsq3 : ‖(3 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I‖ ^ 2 = 9 + (2 * Real.pi * ξ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      have hsq : (1 + (2 * Real.pi * ξ) ^ 2) ^ 2 ≤
          (‖(2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I‖ *
           ‖(3 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I‖) ^ 2 := by
        rw [mul_pow ‖(2 : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * I‖, hsq2, hsq3]
        nlinarith [sq_nonneg (2 * Real.pi * ξ)]
      exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    exact inv_anti₀ (by positivity) hge1
  have hinv := hφ_int.fourierInv_fourier_eq hFφ_int (hφ_cont.continuousAt (x := Real.log y))
  rw [Real.fourierInv_eq'] at hinv
  have hchvar : ∫ ξ : ℝ, Complex.exp (((2 * Real.pi * inner ℝ ξ (Real.log y) : ℝ) : ℂ) * I) • 𝓕 φ ξ =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, Complex.exp (((v * Real.log y : ℝ) : ℂ) * I) /
        (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I)) := by
    have hrew : (fun ξ : ℝ => Complex.exp (((2 * Real.pi * inner ℝ ξ (Real.log y) : ℝ) : ℂ) * I) • 𝓕 φ ξ) =
        fun ξ : ℝ => (fun v : ℝ => Complex.exp (((v * Real.log y : ℝ) : ℂ) * I) /
          (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I))) ((2 * Real.pi) * ξ) := by
      ext ξ
      rw [hFφ ξ, smul_eq_mul, mul_one_div]
      have hinner : inner ℝ ξ (Real.log y) = ξ * Real.log y := by simp [mul_comm]
      rw [hinner]
      congr 2; ring
    rw [hrew, Measure.integral_comp_mul_left
      (fun v : ℝ => Complex.exp (((v * Real.log y : ℝ) : ℂ) * I) /
        (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I))) (2 * Real.pi)]
    rw [abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)),
      Complex.real_smul, Complex.ofReal_inv]
  rw [hchvar] at hinv
  have hmul_y2 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, (y : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) /
        (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I)) =
      (y : ℂ) ^ (2 : ℕ) * φ (Real.log y) := by
    rw [← hinv, ← mul_assoc, mul_comm ((y : ℂ) ^ (2 : ℕ)), mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun v => ?_)
    have hcp : (y : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) =
        (y : ℂ) ^ (2 : ℕ) * Complex.exp (((v * Real.log y : ℝ) : ℂ) * I) := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne'),
        ← Complex.ofReal_log hy.le, mul_add, Complex.exp_add]
      congr 1
      · rw [show (Real.log y : ℂ) * (2 : ℂ) = ((2 * Real.log y : ℝ) : ℂ) by push_cast; ring,
          ← Complex.ofReal_exp, show 2 * Real.log y = Real.log (y ^ 2) by rw [Real.log_pow]; ring,
          Real.exp_log (pow_pos hy 2), Complex.ofReal_pow]
      · congr 1; push_cast; ring
    dsimp only
    rw [hcp]; ring
  rw [hmul_y2]
  dsimp [φ]
  by_cases hy1 : 1 ≤ y
  · rw [if_pos hy1, if_pos (Real.log_nonneg hy1)]
    have h1 : Real.exp (-2 * Real.log y) = y⁻¹ ^ 2 := by
      rw [show -2 * Real.log y = Real.log (y⁻¹ ^ 2) by
        rw [Real.log_pow, Real.log_inv]; ring, Real.exp_log (by positivity)]
    have h2 : Real.exp (-3 * Real.log y) = y⁻¹ ^ 3 := by
      rw [show -3 * Real.log y = Real.log (y⁻¹ ^ 3) by
        rw [Real.log_pow, Real.log_inv]; ring, Real.exp_log (by positivity)]
    rw [h1, h2]
    push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hy.ne']
  · rw [if_neg hy1, if_neg (not_le.mpr (Real.log_neg hy (not_le.mp hy1))), mul_zero]

/-- Integral representation of `rieszMoebiusSum N s` on `Re(w) = 2` via Fubini (`integral_tsum`). -/
theorem rieszMoebiusSum_eq_integral {s : ℂ} (hs : 1 < s.re + 2) {N : ℕ} (hN : 1 ≤ N) :
    rieszMoebiusSum N s =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, (N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) /
        (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I)) *
        BN4.invZeta (s + 2 + (v : ℂ) * I) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
  let f : ℕ → ℝ → ℂ := fun n v =>
    ((moebius (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) *
    (((N : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) /
      (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I))
  have hf_meas : ∀ n : ℕ, AEStronglyMeasurable (f n) volume := fun n => by
    have hcont : Continuous (f n) := by
      refine Continuous.div ?_ ?_ fun v => ?_
      · refine continuous_const.mul ?_
        have hpos : (0 : ℝ) < (N : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
        refine Continuous.comp (g := fun w : ℂ => (((N : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ w) ?_ (by fun_prop)
        rw [continuous_iff_continuousAt]
        intro w
        exact (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hpos.ne'))).continuousAt
      · fun_prop
      · apply mul_ne_zero
        · intro h; have := congrArg Complex.re h; simp at this
        · intro h; have := congrArg Complex.re h; simp at this
    exact hcont.aestronglyMeasurable
  have hf_bound : ∀ (n : ℕ) (v : ℝ),
      ‖f n v‖ ≤ ((N : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ (s.re + 2)) * (1 + v ^ 2)⁻¹ := by
    intro n v
    have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hy_pos : (0 : ℝ) < (N : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
    dsimp [f]
    rw [norm_div, norm_mul, norm_div, norm_mul]
    have hμ : ‖(moebius (n + 1) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n + 1)
    have hns : ‖((n + 1 : ℕ) : ℂ) ^ s‖ = ((n + 1 : ℕ) : ℝ) ^ s.re := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    have hy2 : ‖(((N : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I)‖ =
        ((N : ℝ) / ((n + 1 : ℕ) : ℝ)) ^ (2 : ℝ) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hy_pos]
      simp
    have hden : 1 + v ^ 2 ≤ ‖(2 : ℂ) + (v : ℂ) * I‖ * ‖(3 : ℂ) + (v : ℂ) * I‖ := by
      have h2 : ‖(2 : ℂ) + (v : ℂ) * I‖ ^ 2 = 4 + v ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      have h3 : ‖(3 : ℂ) + (v : ℂ) * I‖ ^ 2 = 9 + v ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
      have hsq : (1 + v ^ 2) ^ 2 ≤ (‖(2 : ℂ) + (v : ℂ) * I‖ * ‖(3 : ℂ) + (v : ℂ) * I‖) ^ 2 := by
        rw [mul_pow, h2, h3]; nlinarith [sq_nonneg v]
      exact le_of_sq_le_sq hsq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [hns, hy2, Real.rpow_two, div_pow]
    have hpow_add : ((n + 1 : ℕ) : ℝ) ^ s.re * ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ) =
        ((n + 1 : ℕ) : ℝ) ^ (s.re + 2) := by
      rw [← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 2, ← Real.rpow_add hn_pos]; norm_cast
    calc ‖(moebius (n + 1) : ℂ)‖ / ((n + 1 : ℕ) : ℝ) ^ s.re * ((N : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) /
          (‖(2 : ℂ) + (v : ℂ) * I‖ * ‖(3 : ℂ) + (v : ℂ) * I‖)
        ≤ 1 / ((n + 1 : ℕ) : ℝ) ^ s.re * ((N : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ 2) / (1 + v ^ 2) := by
          refine div_le_div₀ (by positivity) ?_ (by positivity) hden
          exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hμ (by positivity)) (by positivity)
      _ = ((N : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ (s.re + 2)) * (1 + v ^ 2)⁻¹ := by
          rw [← hpow_add]; field_simp
  have hlint_bound : ∀ n : ℕ, ∫⁻ v : ℝ, ‖f n v‖ₑ ≤
      ENNReal.ofReal (((N : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ (s.re + 2)) * Real.pi) := by
    intro n
    have hdom_int : Integrable (fun v : ℝ => ((N : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ (s.re + 2)) * (1 + v ^ 2)⁻¹) volume :=
      integrable_inv_one_add_sq.const_mul _
    have hdom_val : ∫ v : ℝ, ((N : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ (s.re + 2)) * (1 + v ^ 2)⁻¹ =
        ((N : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ (s.re + 2)) * Real.pi := by
      rw [integral_const_mul, integral_univ_inv_one_add_sq]
    rw [← hdom_val, ofReal_integral_eq_lintegral_ofReal hdom_int (ae_of_all _ fun _ => by positivity)]
    refine lintegral_mono fun v => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hf_bound n v)
  have hsum_lint : ∑' n : ℕ, ∫⁻ v : ℝ, ‖f n v‖ₑ ≠ ⊤ := by
    have hreal_sum : Summable (fun n : ℕ => ((N : ℝ) ^ 2 / ((n + 1 : ℕ) : ℝ) ^ (s.re + 2)) * Real.pi) := by
      have hp : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (s.re + 2))⁻¹) :=
        (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < s.re + 2)).comp_injective Nat.succ_injective
      refine (hp.mul_left ((N : ℝ) ^ 2)).mul_right Real.pi |>.congr fun n => by ring
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hlint_bound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hreal_sum]
    exact ENNReal.ofReal_ne_top
  have hfub := integral_tsum hf_meas hsum_lint
  have hpointwise : ∀ v : ℝ,
      (∑' n : ℕ, f n v) =
      (N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) /
        (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I)) *
        BN4.invZeta (s + 2 + (v : ℂ) * I) := by
    intro v
    set w : ℂ := (2 : ℂ) + (v : ℂ) * I
    have hre_sw : 1 < (s + w).re := by simp [w]; linarith
    have hne1 : s + w ≠ 1 := fun h => by rw [h] at hre_sw; simp at hre_sw
    have hrew : ∀ n : ℕ, f n v =
        ((N : ℂ) ^ w / (w * (w + 1))) *
        ((moebius (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ (s + w)) := by
      intro n
      have hn_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hn_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
      have hdiv_cpow : (((N : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ w =
          (N : ℂ) ^ w / ((n + 1 : ℕ) : ℂ) ^ w := by
        have hy_pos : (0 : ℝ) < (N : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hy_pos.ne'),
          Complex.cpow_def_of_ne_zero hN_ne,
          Complex.cpow_def_of_ne_zero hn_ne,
          ← Complex.exp_sub, ← sub_mul,
          ← Complex.ofReal_log hy_pos.le,
          ← Complex.ofReal_natCast, ← Complex.ofReal_log hN_pos.le,
          ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le,
          ← Complex.ofReal_sub, Real.log_div hN_pos.ne' hn_pos.ne']
      have hcp_add : ((n + 1 : ℕ) : ℂ) ^ (s + w) = ((n + 1 : ℕ) : ℂ) ^ s * ((n + 1 : ℕ) : ℂ) ^ w :=
        Complex.cpow_add _ _ hn_ne
      dsimp [f]
      rw [show (2 : ℂ) + (v : ℂ) * I = w by rfl, show (3 : ℂ) + (v : ℂ) * I = w + 1 by dsimp [w]; ring,
        hdiv_cpow, hcp_add]
      ring
    simp_rw [hrew]
    rw [tsum_mul_left, BN1.tsum_moebius_div_cpow_eq_inv_zeta hre_sw,
      ← BN4.invZeta_of_ne_one hne1]
    congr 1 <;> dsimp [w] <;> ring
  have hRHS : ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, (N : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) /
        (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I)) *
        BN4.invZeta (s + 2 + (v : ℂ) * I) =
      ∑' n : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, f n v := by
    simp_rw [← hpointwise]
    rw [hfub, ← tsum_mul_left]
  rw [hRHS]
  have hterm_eq : ∀ n : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, f n v =
      if n < N then
        (moebius (n + 1) : ℂ) * (1 - ((((n : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ)) /
          ((n + 1 : ℕ) : ℂ) ^ s
      else 0 := by
    intro n
    have hy_pos : (0 : ℝ) < (N : ℝ) / ((n + 1 : ℕ) : ℝ) := by positivity
    have hpull : ∫ v : ℝ, f n v =
        ((moebius (n + 1) : ℂ) / ((n + 1 : ℕ) : ℂ) ^ s) *
        ∫ v : ℝ, (((N : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ ((2 : ℂ) + (v : ℂ) * I) /
          (((2 : ℂ) + (v : ℂ) * I) * ((3 : ℂ) + (v : ℂ) * I)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun v => ?_)
      dsimp [f]; ring
    rw [hpull, ← mul_assoc, mul_comm (((2 * Real.pi : ℝ) : ℂ)⁻¹), mul_assoc,
      riesz_perron_kernel hy_pos]
    have hle_iff : (1 : ℝ) ≤ (N : ℝ) / ((n + 1 : ℕ) : ℝ) ↔ n < N := by
      rw [one_le_div (by positivity : (0 : ℝ) < (n + 1 : ℕ))]
      exact_mod_cast Nat.succ_le_iff
    by_cases hn : n < N
    · rw [if_pos (hle_iff.mpr hn), if_pos hn]
      have hinv : ((((N : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ))⁻¹ =
          ((((n : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ) := by
        push_cast; field_simp [hN_ne]
      rw [hinv]; ring
    · rw [if_neg (mt hle_iff.mp hn), if_neg hn, mul_zero]
  simp_rw [hterm_eq]
  rw [tsum_eq_sum (s := Finset.range N) (fun n hn => if_neg (by simpa [Finset.mem_range] using hn)),
    rieszMoebiusSum]
  rw [Fin.sum_univ_eq_sum_range (fun n : ℕ =>
    (moebius (n + 1) : ℂ) * (1 - ((((n : ℝ) + 1) / (N : ℝ) : ℝ) : ℂ)) / ((n + 1 : ℕ) : ℂ) ^ s)]
  refine Finset.sum_congr rfl fun n hn => (if_pos (Finset.mem_range.mp hn)).symm

end BN5

open Complex MeasureTheory Set Filter ArithmeticFunction
open scoped Topology

private def vertical (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I

@[simp] private lemma vertical_re (σ t : ℝ) : (vertical σ t).re = σ := by
  simp [vertical]

@[simp] private lemma vertical_im (σ t : ℝ) : (vertical σ t).im = t := by
  simp [vertical]

private lemma integrable_height_rpow {p : ℝ} (hp : p < -1) :
    Integrable (fun t : ℝ => (2 + |t|) ^ p) := by
  have hj : Integrable (fun t : ℝ => (1 + ‖t‖) ^ p) := by
    simpa using (integrable_one_add_norm (E := ℝ) (μ := volume) (r := -p)
      (by simp; linarith))
  refine hj.mono' ?_ (ae_of_all _ fun t => ?_)
  · exact (continuous_const.add continuous_abs).rpow_const
      (fun t => Or.inl (show (2 + |t| : ℝ) ≠ 0 by positivity)) |>.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _), Real.norm_eq_abs]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)

/-- Holomorphic integrands with integrable power decay have equal integrals on both vertical sides. -/
private lemma vertical_integral_shift {F : ℂ → ℂ} {a b B p : ℝ}
    (ha : 1 / 2 < a) (hab : a ≤ b) (hp : p < -1)
    (hF : DifferentiableOn ℂ F {z : ℂ | 1 / 2 < z.re})
    (hbound : ∀ σ ∈ Icc a b, ∀ t : ℝ, ‖F (vertical σ t)‖ ≤ B * (2 + |t|) ^ p) :
    (∫ t : ℝ, F (vertical b t)) = ∫ t : ℝ, F (vertical a t) := by
  have hint (σ : ℝ) (hσ : σ ∈ Icc a b) :
      Integrable (fun t : ℝ => F (vertical σ t)) := by
    have hc : Continuous (fun t : ℝ => F (vertical σ t)) := by
      exact hF.continuousOn.comp_continuous (by unfold vertical; fun_prop)
        (fun t => by simpa using ha.trans_le hσ.1)
    exact ((integrable_height_rpow hp).const_mul B).mono' hc.aestronglyMeasurable
      (ae_of_all _ (hbound σ hσ))
  have hhor (sgn : ℝ) (hsgn : |sgn| = 1) :
      Tendsto (fun T : ℝ => ∫ σ in a..b, F (vertical σ (sgn * T))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun T : ℝ => (B * (b - a)) * (2 + T) ^ p) atTop (𝓝 0) := by
      have ht : Tendsto (fun T : ℝ => 2 + T) atTop atTop :=
        tendsto_const_nhds.add_atTop tendsto_id
      have h := (tendsto_rpow_neg_atTop (show 0 < -p by linarith)).comp ht
      simpa [Function.comp_def] using h.const_mul (B * (b - a))
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    have h := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun σ : ℝ => F (vertical σ (sgn * T)))
      (a := a) (b := b) (C := B * (2 + T) ^ p) (fun σ hσ => by
        rw [uIoc_of_le hab] at hσ
        simpa [abs_mul, hsgn, abs_of_nonneg hT] using hbound σ ⟨hσ.1.le, hσ.2⟩ (sgn * T))
    simpa [abs_of_nonneg (sub_nonneg.mpr hab), mul_right_comm] using h
  have hbot : Tendsto (fun T : ℝ => ∫ σ in a..b, F (vertical σ (-T))) atTop (𝓝 0) := by
    simpa using hhor (-1) (by norm_num)
  have htop : Tendsto (fun T : ℝ => ∫ σ in a..b, F (vertical σ T)) atTop (𝓝 0) := by
    simpa using hhor 1 (by norm_num)
  have hr := intervalIntegral_tendsto_integral (hint b ⟨hab, le_rfl⟩)
    tendsto_neg_atTop_atBot tendsto_id
  have hl := intervalIntegral_tendsto_integral (hint a ⟨le_rfl, hab⟩)
    tendsto_neg_atTop_atBot tendsto_id
  have hlim := ((hbot.sub htop).add (hr.const_mul I)).sub (hl.const_mul I)
  simp only [sub_zero, zero_add] at hlim
  have hrect (T : ℝ) :
      ((∫ σ in a..b, F (vertical σ (-T))) - (∫ σ in a..b, F (vertical σ T))) +
      I * (∫ t in (-T)..T, F (vertical b t)) -
      I * (∫ t in (-T)..T, F (vertical a t)) = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      (vertical a (-T)) (vertical b T) (hF.mono (by
        rintro z ⟨hz, -⟩
        rw [vertical_re, vertical_re, uIcc_of_le hab] at hz
        exact ha.trans_le hz.1))
    simp only [vertical_re, vertical_im, smul_eq_mul] at h
    simpa only [vertical] using h
  have heq := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr (fun T => (hrect T).symm))
  exact mul_left_cancel₀ I_ne_zero (sub_eq_zero.mp heq)

private noncomputable def smoothedSum (n : ℕ) : ℂ :=
  (n : ℂ) * BN5.rieszMoebiusSum n 0

private lemma smoothedSum_eq {n : ℕ} (hn : 0 < n) :
    smoothedSum n =
      ∑ i ∈ Finset.range n, (moebius (i + 1) : ℂ) * ((n : ℂ) - ((i + 1 : ℕ) : ℂ)) := by
  rw [smoothedSum, BN5.rieszMoebiusSum]
  simp only [Complex.cpow_zero, div_one]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ =>
    (moebius (i + 1) : ℂ) * (1 - ((((i : ℝ) + 1) / (n : ℝ) : ℝ) : ℂ))),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  field_simp [Nat.cast_ne_zero.mpr hn.ne']

private lemma smoothedSum_succ_sub {n : ℕ} (hn : 0 < n) :
    smoothedSum (n + 1) - smoothedSum n =
      ∑ i ∈ Finset.range n, (moebius (i + 1) : ℂ) := by
  rw [smoothedSum_eq (by omega : 0 < n + 1), smoothedSum_eq hn, Finset.sum_range_succ,
    sub_self, mul_zero, add_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  push_cast
  ring

private noncomputable def weightedIntegrand (x : ℝ) (s : ℂ) : ℂ :=
  BN4.invZeta s * ((x : ℂ) ^ (s + 1) / (s * (s + 1)))

private noncomputable def perronFactor : ℂ := ((2 * Real.pi : ℝ) : ℂ)⁻¹

private lemma smoothedSum_eq_integral {n : ℕ} (hn : 0 < n) :
    smoothedSum n = perronFactor * ∫ t : ℝ, weightedIntegrand n (vertical 2 t) := by
  rw [perronFactor, smoothedSum, BN5.rieszMoebiusSum_eq_integral (s := 0) (by norm_num) hn, mul_left_comm,
    ← integral_const_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun t => ?_)
  have hz : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have he : (3 : ℂ) + (t : ℂ) * I = vertical 2 t + 1 := by unfold vertical; push_cast; ring
  simp only [zero_add, weightedIntegrand, Complex.ofReal_natCast, he, Complex.cpow_add (vertical 2 t) 1 hz,
    Complex.cpow_one]
  dsimp [vertical]
  ring

private lemma height_le_norm {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    2 + |s.im| ≤ 5 * ‖s‖ := by
  have hre := Complex.abs_re_le_norm s
  rw [abs_of_nonneg (by linarith : 0 ≤ s.re)] at hre
  linarith [Complex.abs_im_le_norm s]

private lemma height_sq_le_norm_mul {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    (2 + |s.im|) ^ 2 / 25 ≤ ‖s‖ * ‖s + 1‖ := by
  have h₁ : (2 + |s.im|) / 5 ≤ ‖s‖ := by linarith [height_le_norm hs]
  have hs' : 1 / 2 ≤ (s + 1).re := by simp; linarith
  have h₂ : (2 + |s.im|) / 5 ≤ ‖s + 1‖ := by
    have h := height_le_norm hs'
    simp only [Complex.add_im, Complex.one_im, add_zero] at h
    linarith
  nlinarith only [mul_le_mul h₁ h₂ (by positivity) (norm_nonneg s)]

private lemma weightedIntegrand_bound {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 1 / 2 ≤ s.re)
    {C η : ℝ} (hZ : ‖BN4.invZeta s‖ ≤ C * (2 + |s.im|) ^ η) :
    ‖weightedIntegrand x s‖ ≤ 25 * C * x ^ (s.re + 1) * (2 + |s.im|) ^ (η - 2) := by
  let U : ℝ := 2 + |s.im|
  have hU : 0 < U := by dsimp [U]; positivity
  have hprod := height_sq_le_norm_mul hs
  change U ^ 2 / 25 ≤ ‖s‖ * ‖s + 1‖ at hprod
  rw [weightedIntegrand, norm_mul, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    Complex.add_re, Complex.one_re]
  calc
    ‖BN4.invZeta s‖ * (x ^ (s.re + 1) / (‖s‖ * ‖s + 1‖))
        ≤ (C * U ^ η) * (x ^ (s.re + 1) / (U ^ 2 / 25)) :=
      mul_le_mul hZ (div_le_div_of_nonneg_left (by positivity) (by positivity) hprod)
        (by positivity) ((norm_nonneg _).trans hZ)
    _ = _ := by
      change C * U ^ η * (x ^ (s.re + 1) / (U ^ 2 / 25)) =
        25 * C * x ^ (s.re + 1) * U ^ (η - 2)
      rw [Real.rpow_sub hU, Real.rpow_two]
      field_simp [hU.ne']

private lemma differentiableOn_weightedIntegrand (rh : RiemannHypothesis)
    {x : ℝ} (hx : 0 < x) :
    DifferentiableOn ℂ (weightedIntegrand x) {s : ℂ | 1 / 2 < s.re} := by
  have hp : Differentiable ℂ (fun s : ℂ => (x : ℂ) ^ (s + 1)) := fun s =>
    ((differentiableAt_id.add_const (1 : ℂ)).const_cpow
      (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne')) : _)
  apply (BN4.differentiableOn_invZeta rh).mul
  refine hp.differentiableOn.div (by fun_prop) fun s (hs : 1 / 2 < s.re) => ?_
  exact mul_ne_zero (fun h => by simp [h] at hs; linarith)
    (fun h => by have h' := congrArg Complex.re h; simp at h'; linarith)

private lemma smoothedSum_on_line (rh : RiemannHypothesis)
    {a C η : ℝ} (ha : 1 / 2 < a) (ha2 : a ≤ 2) (hC : 0 ≤ C) (hη : η < 1)
    (hZ : ∀ s : ℂ, a ≤ s.re → ‖BN4.invZeta s‖ ≤ C * (2 + |s.im|) ^ η)
    {n : ℕ} (hn : 0 < n) :
    Integrable (fun t : ℝ => weightedIntegrand n (vertical a t)) ∧
      smoothedSum n = perronFactor * ∫ t : ℝ, weightedIntegrand n (vertical a t) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hF := differentiableOn_weightedIntegrand rh hn0
  let B : ℝ := 25 * C * (n : ℝ) ^ (3 : ℝ)
  have hbound (σ : ℝ) (hσ : σ ∈ Icc a 2) (t : ℝ) :
      ‖weightedIntegrand n (vertical σ t)‖ ≤ B * (2 + |t|) ^ (η - 2) := by
    have hs : a ≤ (vertical σ t).re := by simpa using hσ.1
    have h := weightedIntegrand_bound hn0 (ha.le.trans hs) (hZ _ hs)
    rw [vertical_re, vertical_im] at h
    apply h.trans
    have hpow := Real.rpow_le_rpow_of_exponent_le hn1 (show σ + 1 ≤ 3 by linarith [hσ.2])
    dsimp [B]
    gcongr
  have hint : Integrable (fun t : ℝ => weightedIntegrand n (vertical a t)) := by
    have hc : Continuous (fun t : ℝ => weightedIntegrand n (vertical a t)) :=
      hF.continuousOn.comp_continuous (by unfold vertical; fun_prop) (fun _ => by simpa using ha)
    exact ((integrable_height_rpow (show η - 2 < -1 by linarith)).const_mul B).mono'
      hc.aestronglyMeasurable (ae_of_all _ (hbound a ⟨le_rfl, ha2⟩))
  refine ⟨hint, ?_⟩
  rw [smoothedSum_eq_integral hn,
    vertical_integral_shift ha ha2 (show η - 2 < -1 by linarith) hF hbound]

/-- At low heights the difference of the two weights is bounded using its derivative. -/
private lemma norm_cpow_succ_sub {x : ℝ} (hx : 0 < x) {s : ℂ} (hs : 0 ≤ s.re) :
    ‖((x + 1 : ℝ) : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)‖ ≤
      ‖s + 1‖ * (x + 1) ^ s.re := by
  have hs1 : s + 1 ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    simp at h'
    linarith
  have hderiv (y : ℝ) (hy : y ∈ Icc x (x + 1)) :
      HasDerivWithinAt (fun z : ℝ => (z : ℂ) ^ (s + 1)) ((s + 1) * (y : ℂ) ^ s)
        (Icc x (x + 1)) y := by
    have hd := hasDerivAt_ofReal_cpow_const (hx.trans_le hy.1).ne' hs1
    rw [add_sub_cancel_right] at hd
    exact hd.hasDerivWithinAt
  have hbound (y : ℝ) (hy : y ∈ Icc x (x + 1)) :
      ‖(s + 1) * (y : ℂ) ^ s‖ ≤ ‖s + 1‖ * (x + 1) ^ s.re := by
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (hx.trans_le hy.1)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx.trans_le hy.1).le hy.2 hs)
      (norm_nonneg _)
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbound
    (convex_Icc x (x + 1)) (left_mem_Icc.mpr (by linarith)) (right_mem_Icc.mpr (by linarith))
  simpa only [add_sub_cancel_left, norm_one, mul_one] using hm

/-- Interpolate the derivative estimate and the separate estimates on the two weights. -/
private lemma weightedIntegrand_sub_bound {x : ℝ} (hx : 0 < x)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) {C η θ : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hθ1 : θ ≤ 1) (hZ : ‖BN4.invZeta s‖ ≤ C * (2 + |s.im|) ^ η) :
    ‖weightedIntegrand (x + 1) s - weightedIntegrand x s‖ ≤
      50 * C * (x + 1) ^ (s.re + θ) * (2 + |s.im|) ^ (η - 1 - θ) := by
  let U : ℝ := 2 + |s.im|
  let y : ℝ := x + 1
  have hU : 0 < U := by dsimp [U]; positivity
  have hy : 0 < y := by dsimp [y]; positivity
  have hden : U / 5 ≤ ‖s‖ := by linarith [height_le_norm hs]
  have hs0 : 0 < ‖s‖ := (by positivity : 0 < U / 5).trans_le hden
  have hs1 : 0 < ‖s + 1‖ := by
    have h := height_sq_le_norm_mul hs
    by_contra! hle
    rw [le_antisymm hle (norm_nonneg _), mul_zero] at h
    exact (not_le_of_gt (by positivity : 0 < (2 + |s.im|) ^ 2 / 25)) h
  have hshort :
      ‖weightedIntegrand y s - weightedIntegrand x s‖ ≤ 5 * C * y ^ s.re * U ^ (η - 1) := by
    simp only [weightedIntegrand, ← mul_sub, ← sub_div, norm_mul, norm_div]
    calc
      ‖BN4.invZeta s‖ * (‖(y : ℂ) ^ (s + 1) - (x : ℂ) ^ (s + 1)‖ / (‖s‖ * ‖s + 1‖))
          ≤ (C * U ^ η) * ((‖s + 1‖ * y ^ s.re) / (‖s‖ * ‖s + 1‖)) :=
        mul_le_mul hZ (div_le_div_of_nonneg_right (norm_cpow_succ_sub hx (by linarith)) (by positivity))
          (by positivity) (by positivity)
      _ = (C * U ^ η) * (y ^ s.re / ‖s‖) := by field_simp [hs0.ne', hs1.ne']
      _ ≤ (C * U ^ η) * (y ^ s.re / (U / 5)) :=
        mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) (by positivity) hden)
          (by positivity)
      _ = _ := by
        rw [Real.rpow_sub_one hU.ne']
        field_simp [hU.ne']
  have hlong :
      ‖weightedIntegrand y s - weightedIntegrand x s‖ ≤ 50 * C * y ^ (s.re + 1) * U ^ (η - 2) := by
    have hle : x ^ (s.re + 1) ≤ y ^ (s.re + 1) :=
      Real.rpow_le_rpow hx.le (by dsimp [y]; linarith) (by linarith)
    have h₁ := weightedIntegrand_bound hy hs hZ
    have h₂ := weightedIntegrand_bound hx hs hZ
    change ‖weightedIntegrand y s‖ ≤ 25 * C * y ^ (s.re + 1) * U ^ (η - 2) at h₁
    change ‖weightedIntegrand x s‖ ≤ 25 * C * x ^ (s.re + 1) * U ^ (η - 2) at h₂
    have h₃ : ‖weightedIntegrand x s‖ ≤ 25 * C * y ^ (s.re + 1) * U ^ (η - 2) :=
      h₂.trans (by gcongr)
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₃).trans_eq (by ring))
  change ‖weightedIntegrand y s - weightedIntegrand x s‖ ≤
    50 * C * y ^ (s.re + θ) * U ^ (η - 1 - θ)
  rcases le_or_gt U y with hUy | hyU
  · have hpow := Real.rpow_le_rpow hU.le hUy hθ
    calc
      ‖weightedIntegrand y s - weightedIntegrand x s‖
          ≤ 5 * C * y ^ s.re * U ^ (η - 1) := hshort
      _ = 5 * C * y ^ s.re * U ^ θ * U ^ (η - 1 - θ) := by
        rw [mul_assoc (5 * C * y ^ s.re), ← Real.rpow_add hU]
        congr 1
        ring_nf
      _ ≤ 50 * C * y ^ (s.re + θ) * U ^ (η - 1 - θ) := by
        rw [Real.rpow_add hy, ← mul_assoc]
        gcongr
        norm_num
  · have hpow := Real.rpow_le_rpow hy.le hyU.le (sub_nonneg.mpr hθ1)
    calc
      ‖weightedIntegrand y s - weightedIntegrand x s‖
          ≤ 50 * C * y ^ (s.re + 1) * U ^ (η - 2) := hlong
      _ = 50 * C * y ^ (s.re + θ) * (y ^ (1 - θ) * U ^ (η - 2)) := by
        rw [show s.re + 1 = (s.re + θ) + (1 - θ) by ring, Real.rpow_add hy]
        ring
      _ ≤ 50 * C * y ^ (s.re + θ) * U ^ (η - 1 - θ) := by
        rw [show η - 1 - θ = (1 - θ) + (η - 2) by ring, Real.rpow_add hU]
        gcongr

private lemma summatory_bound (rh : RiemannHypothesis)
    {a C η θ : ℝ} (ha : 1 / 2 < a) (ha2 : a ≤ 2) (hC : 0 ≤ C)
    (hη : η < θ) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1)
    (hZ : ∀ s : ℂ, a ≤ s.re → ‖BN4.invZeta s‖ ≤ C * (2 + |s.im|) ^ η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 0 < n →
      ‖∑ i ∈ Finset.range n, (moebius (i + 1) : ℂ)‖ ≤ K * ((n : ℝ) + 1) ^ (a + θ) := by
  let f : ℝ → ℝ := fun t => (2 + |t|) ^ (η - 1 - θ)
  have hf : Integrable f := integrable_height_rpow (by linarith)
  have hf_nonneg : 0 ≤ ∫ t : ℝ, f t := integral_nonneg (fun _ => by dsimp [f]; positivity)
  refine ⟨‖perronFactor‖ * (50 * C) * (∫ t : ℝ, f t), by positivity, ?_⟩
  intro n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨hI, hn_eq⟩ := smoothedSum_on_line rh ha ha2 hC (hη.trans_le hθ1) hZ hn
  obtain ⟨hJ, hn1_eq⟩ := smoothedSum_on_line rh ha ha2 hC (hη.trans_le hθ1) hZ
    (by omega : 0 < n + 1)
  rw [← smoothedSum_succ_sub hn, hn1_eq, hn_eq, ← mul_sub, ← integral_sub hJ hI, norm_mul]
  have hle (t : ℝ) :
      ‖weightedIntegrand (↑(n + 1 : ℕ)) (vertical a t) - weightedIntegrand n (vertical a t)‖ ≤
        (50 * C * ((n : ℝ) + 1) ^ (a + θ)) * f t := by
    have hs : a ≤ (vertical a t).re := by simp
    simpa [f, Nat.cast_add] using weightedIntegrand_sub_bound hn0 (ha.le.trans hs) hC hθ hθ1 (hZ _ hs)
  have hnorm :
      ‖∫ t : ℝ, weightedIntegrand (↑(n + 1 : ℕ)) (vertical a t) -
        weightedIntegrand n (vertical a t)‖ ≤
        (50 * C * ((n : ℝ) + 1) ^ (a + θ)) * (∫ t : ℝ, f t) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← integral_const_mul]
    exact integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      (hf.const_mul _) (ae_of_all _ hle)
  exact (mul_le_mul_of_nonneg_left hnorm (norm_nonneg _)).trans_eq (by ring)

private lemma countSign_sub_eq (n : ℕ) :
    (OMA.S_oeis_a070548.countSign 1 n : ℝ) - OMA.S_oeis_a070548.countSign (-1) n =
      ∑ i ∈ Finset.range n, (moebius (i + 1) : ℝ) := by
  classical
  have hi : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_Ico]
    omega
  have hsum : (∑ k ∈ Finset.Icc 1 n, (moebius k : ℝ)) =
      ∑ i ∈ Finset.range n, (moebius (i + 1) : ℝ) := by
    rw [hi, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
    simp only [add_comm 1]
  rw [← hsum]
  simp only [OMA.S_oeis_a070548.countSign, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rcases eq_or_ne (moebius k) 0 with hz | hz
  · simp [hz]
  · rcases moebius_ne_zero_iff_eq_or.mp hz with hp | hm
    · norm_num [hp]
    · norm_num [hm]

theorem signCount_bound (rh : RiemannHypothesis) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N,
      |(OMA.S_oeis_a070548.countSign 1 n : ℝ) - OMA.S_oeis_a070548.countSign (-1) n| <
        (n : ℝ) ^ (1 / 2 + ε) := by
  let δ : ℝ := min (ε / 4) (1 / 8)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ8 : δ ≤ 1 / 8 := min_le_right _ _
  have hδe : δ ≤ ε / 4 := min_le_left _ _
  let a : ℝ := 1 / 2 + δ
  obtain ⟨C, hC, hZ⟩ := BN4.norm_invZeta_le_rpow rh hδ (by linarith) (show 0 < δ / 2 by positivity)
  obtain ⟨K, hK, hM⟩ := summatory_bound rh (a := a) (θ := δ)
    (by dsimp [a]; linarith) (by dsimp [a]; linarith) hC.le (by linarith) hδ.le (by linarith) hZ
  have hgap : 0 < ε - 2 * δ := by linarith
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε - 2 * δ)) atTop atTop :=
    (tendsto_rpow_atTop hgap).comp tendsto_natCast_atTop_atTop
  apply eventually_atTop.mp
  filter_upwards [eventually_ge_atTop (1 : ℕ), hlim.eventually_gt_atTop (K * 2 ^ (a + δ))]
    with n hn hlt
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  rw [countSign_sub_eq, ← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  calc
    ‖∑ i ∈ Finset.range n, (moebius (i + 1) : ℂ)‖
        ≤ K * ((n : ℝ) + 1) ^ (a + δ) := hM n hn
    _ ≤ K * (2 * (n : ℝ)) ^ (a + δ) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith) (by dsimp [a]; positivity)) hK
    _ = (K * 2 ^ (a + δ)) * (n : ℝ) ^ (a + δ) := by rw [Real.mul_rpow (by norm_num) hn0.le, mul_assoc]
    _ < (n : ℝ) ^ (a + δ) * (n : ℝ) ^ (ε - 2 * δ) := by
      rw [mul_comm ((n : ℝ) ^ (a + δ))]
      exact mul_lt_mul_of_pos_right hlt (by positivity)
    _ = (n : ℝ) ^ (1 / 2 + ε) := by rw [← Real.rpow_add hn0]; dsimp [a]; ring_nf

end OMA.MoebiusSignCount

theorem OMA.solution : OMA.R_oeis_a070548_R1_H2_R1.H1 :=
  OMA.MoebiusSignCount.signCount_bound

import OMAReductions.R_arxiv_2404_18333_R1
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Integral

/-!
# Proof of Step H3 for Stationary Bingham-Stokes H2 Regularity

Proves Step H3 of `arxiv-2404.18333.R1`: for any bounded connected C3.1 domain and any solution of
the stationary Bingham-Stokes variational inequality (2.1), constructs the regularized solutions
along `1 / (n + 1)` via strongly convex minimization on the closed divergence-free H1 subspace
(using an elementary Poincare inequality on C3.1 domains via shifted bump mollification, coordinate
box Poincare, boundary subgraph Poincare, and finite open-cover gluing) and proves strong L2
gradient convergence to the variational inequality solution.
-/

namespace OMA.P_arxiv_2404_18333_R1_H3_Poincare

open OMA.S_arxiv_2404_18333
open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

-- Section P1: Zero mean for divergence-free fields with zero normal trace

private lemma integral_eq_zero_of_divFree {d : ℕ} {Ω : Set (Space d)}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    {v : Field d} (hdiv : HasZeroDivergenceAndNormalTrace Ω v) :
    ∀ i : Fin d, (∫ x in Ω, v x i) = 0 := by
  intro i
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : Space d)
  set R1 : ℝ := max R 1
  have hR1_pos : 0 < R1 := lt_of_lt_of_le one_pos (le_max_right R 1)
  have hsub : Ω ⊆ Metric.closedBall (0 : Space d) R1 :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 1))
  let b : ContDiffBump (0 : Space d) := ⟨R1, R1 + 1, hR1_pos, by linarith⟩
  let φ : Space d → ℝ := fun x => x i * b x
  have hφ_smooth : ContDiff ℝ ∞ φ := (EuclideanSpace.proj i).contDiff.mul b.contDiff
  have hφ_supp : HasCompactSupport φ := b.hasCompactSupport.mul_left
  have hzero := hdiv φ hφ_smooth hφ_supp
  have hcoord : ∀ x ∈ Ω, ∀ j : Fin d, coordinateDerivative j φ x = if j = i then 1 else 0 := by
    intro x hx j
    have hev : φ =ᶠ[𝓝 x] fun y : Space d => y i := by
      filter_upwards [hopen.mem_nhds hx] with y hy
      dsimp only [φ]
      rw [b.one_of_mem_closedBall (hsub hy), mul_one]
    have hfd : fderiv ℝ φ x = (EuclideanSpace.proj i : Space d →L[ℝ] ℝ) := by
      rw [hev.fderiv_eq]
      exact (EuclideanSpace.proj i : Space d →L[ℝ] ℝ).fderiv
    unfold coordinateDerivative
    rw [hfd]
    change (EuclideanSpace.single j (1 : ℝ)).ofLp i = if j = i then 1 else 0
    rw [PiLp.single_apply]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  have hsum : ∀ x ∈ Ω, (∑ j : Fin d, v x j * coordinateDerivative j φ x) = v x i := by
    intro x hx
    calc
      (∑ j : Fin d, v x j * coordinateDerivative j φ x)
          = ∑ j : Fin d, v x j * (if j = i then 1 else 0) :=
            Finset.sum_congr rfl fun j _ => by rw [hcoord x hx j]
      _ = ∑ j : Fin d, if j = i then v x j else 0 :=
            Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      _ = v x i := by simp
  rw [← setIntegral_congr_fun hopen.measurableSet hsum]
  exact hzero

-- Section P2: L2 continuity of translation

private lemma memLp_sq_integral_eq_eLpNorm {d : ℕ} {F : Space d → ℝ} (hF : MemLp F 2 volume) :
    (∫ x : Space d, (F x) ^ 2) = (eLpNorm F 2 volume).toReal ^ 2 := by
  have h := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := (volume : Measure (Space d)))
    (f := F) (by norm_num : (2 : ENNReal) ≠ 0) (by norm_num : (2 : ENNReal) ≠ ⊤)
  have h2 : (2 : ENNReal).toReal = 2 := by norm_num
  rw [h2] at h
  have hsq_nn : ∀ x : Space d, (0 : ℝ) ≤ (F x) ^ 2 := fun x => sq_nonneg (F x)
  have hlint : ∫⁻ x : Space d, ENNReal.ofReal ((F x) ^ 2) = (eLpNorm F 2 volume) ^ (2 : ℕ) := by
    have hpow : (eLpNorm F 2 volume) ^ (2 : ℝ) = ∫⁻ x : Space d, ‖F x‖ₑ ^ (2 : ℝ) := by
      rw [h, ← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
    rw [← ENNReal.rpow_two, hpow]
    refine lintegral_congr fun x => ?_
    rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  have hint_eq := integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hsq_nn)
    (hF.integrable_sq.aestronglyMeasurable)
  rw [hint_eq, hlint, ENNReal.toReal_pow]

private lemma tendsto_l2_translate {d : ℕ} {F : Space d → ℝ} (hF : MemLp F 2 volume) :
    Tendsto (fun z : Space d => ∫ x : Space d, (F (x + z) - F x) ^ 2) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hη_pos : 0 < Real.sqrt ε / 4 := by positivity
  obtain ⟨g, hg_supp, hFg_le, hg_cont, hg_memLp⟩ :=
    hF.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num : (2 : ENNReal) ≠ ⊤)
      (ENNReal.ofReal_pos.mpr hη_pos).ne'
  have hFg_memLp : MemLp (fun x => F x - g x) 2 volume := hF.sub hg_memLp
  have hFg_sq : (∫ x : Space d, (F x - g x) ^ 2) ≤ ε / 16 := by
    have heq : (∫ x : Space d, (F x - g x) ^ 2) = (eLpNorm (F - g) 2 volume).toReal ^ 2 :=
      memLp_sq_integral_eq_eLpNorm hFg_memLp
    rw [heq]
    have hto : (eLpNorm (F - g) 2 volume).toReal ≤ Real.sqrt ε / 4 := by
      have hle := ENNReal.toReal_mono ENNReal.ofReal_ne_top hFg_le
      rwa [ENNReal.toReal_ofReal hη_pos.le] at hle
    have hsq_le : (eLpNorm (F - g) 2 volume).toReal ^ 2 ≤ (Real.sqrt ε / 4) ^ 2 :=
      sq_le_sq' (by linarith [ENNReal.toReal_nonneg (a := eLpNorm (F - g) 2 volume)]) hto
    have hsq_r : (Real.sqrt ε / 4) ^ 2 = ε / 16 := by
      rw [div_pow, Real.sq_sqrt hε.le]; norm_num
    linarith
  have hg_uc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  -- Support K of g has a compact 1-neighborhood K1 with finite measure
  let K : Set (Space d) := tsupport g
  have hK_comp : IsCompact K := hg_supp
  have hK_bdd : Bornology.IsBounded K := hK_comp.isBounded
  obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : Space d)
  let B : Set (Space d) := Metric.closedBall (0 : Space d) (max R 0 + 1)
  have hB_meas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
  have hB_fin : volume B < ⊤ := Metric.isBounded_closedBall.measure_lt_top
  set volB : ℝ := (volume B).toReal
  have hvolB_nn : 0 ≤ volB := ENNReal.toReal_nonneg
  have hα_pos : 0 < Real.sqrt (ε / (12 * (volB + 1))) := by positivity
  rw [Metric.uniformContinuous_iff] at hg_uc
  obtain ⟨δ0, hδ0_pos, hδ0⟩ := hg_uc _ hα_pos
  set δ : ℝ := min δ0 1
  have hδ_pos : 0 < δ := lt_min hδ0_pos one_pos
  filter_upwards [Metric.ball_mem_nhds (0 : Space d) hδ_pos] with z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hz_lt_δ0 : ‖z‖ < δ0 := lt_of_lt_of_le hz (min_le_left _ _)
  have hz_lt_1 : ‖z‖ < 1 := lt_of_lt_of_le hz (min_le_right _ _)
  have hF_shift : MemLp (fun x => F (x + z)) 2 volume :=
    hF.comp_measurePreserving (measurePreserving_add_right volume z)
  have hg_shift : MemLp (fun x => g (x + z)) 2 volume :=
    hg_memLp.comp_measurePreserving (measurePreserving_add_right volume z)
  have hI_nn : 0 ≤ ∫ x : Space d, (F (x + z) - F x) ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hI_nn]
  have hpt : ∀ x : Space d, (F (x + z) - F x) ^ 2 ≤
      3 * (F (x + z) - g (x + z)) ^ 2 + 3 * (g (x + z) - g x) ^ 2 + 3 * (g x - F x) ^ 2 := by
    intro x
    have h1 : F (x + z) - F x = (F (x + z) - g (x + z)) + (g (x + z) - g x) + (g x - F x) := by ring
    rw [h1]
    nlinarith [sq_nonneg ((F (x + z) - g (x + z)) - (g (x + z) - g x)),
      sq_nonneg ((g (x + z) - g x) - (g x - F x)),
      sq_nonneg ((F (x + z) - g (x + z)) - (g x - F x))]
  have hint1 : Integrable (fun x => (F (x + z) - g (x + z)) ^ 2) volume :=
    (hF_shift.sub hg_shift).integrable_sq
  have hint2 : Integrable (fun x => (g (x + z) - g x) ^ 2) volume :=
    (hg_shift.sub hg_memLp).integrable_sq
  have hint3 : Integrable (fun x => (g x - F x) ^ 2) volume :=
    (hg_memLp.sub hF).integrable_sq
  have hintL : Integrable (fun x => (F (x + z) - F x) ^ 2) volume :=
    (hF_shift.sub hF).integrable_sq
  have hint12 : Integrable (fun x => 3 * (F (x + z) - g (x + z)) ^ 2 + 3 * (g (x + z) - g x) ^ 2) volume :=
    (hint1.const_mul 3).add (hint2.const_mul 3)
  have hint123 : Integrable (fun x =>
      (3 * (F (x + z) - g (x + z)) ^ 2 + 3 * (g (x + z) - g x) ^ 2) + 3 * (g x - F x) ^ 2) volume :=
    hint12.add (hint3.const_mul 3)
  have hle_sum : (∫ x : Space d, (F (x + z) - F x) ^ 2) ≤
      3 * (∫ x : Space d, (F (x + z) - g (x + z)) ^ 2) +
      3 * (∫ x : Space d, (g (x + z) - g x) ^ 2) +
      3 * (∫ x : Space d, (g x - F x) ^ 2) := by
    have hmono := integral_mono hintL hint123 hpt
    rw [integral_add hint12 (hint3.const_mul 3), integral_add (hint1.const_mul 3) (hint2.const_mul 3),
      integral_const_mul, integral_const_mul, integral_const_mul] at hmono
    exact hmono
  have hterm1 : (∫ x : Space d, (F (x + z) - g (x + z)) ^ 2) = ∫ x : Space d, (F x - g x) ^ 2 :=
    integral_add_right_eq_self (fun x => (F x - g x) ^ 2) z
  have hterm3 : (∫ x : Space d, (g x - F x) ^ 2) = ∫ x : Space d, (F x - g x) ^ 2 :=
    integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have hterm2 : (∫ x : Space d, (g (x + z) - g x) ^ 2) ≤ ε / 12 := by
    have hsupp : ∀ x : Space d, x ∉ B → (g (x + z) - g x) ^ 2 = 0 := by
      intro x hxB
      have hgx : g x = 0 := by
        by_contra hne
        have hxK : x ∈ K := subset_tsupport g hne
        have hnorm : ‖x‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxK
        exact hxB (by simp only [B, Metric.mem_closedBall, dist_zero_right]; linarith [le_max_left R 0])
      have hgxz : g (x + z) = 0 := by
        by_contra hne
        have hxzK : x + z ∈ K := subset_tsupport g hne
        have hnorm : ‖x + z‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hxzK
        have hnx : ‖x‖ ≤ ‖x + z‖ + ‖z‖ := by
          calc ‖x‖ = ‖(x + z) - z‖ := by abel_nf
            _ ≤ ‖x + z‖ + ‖z‖ := norm_sub_le _ _
        exact hxB (by simp only [B, Metric.mem_closedBall, dist_zero_right]; linarith [le_max_left R 0])
      rw [hgx, hgxz]; norm_num
    have heq_set : (∫ x : Space d, (g (x + z) - g x) ^ 2) = ∫ x in B, (g (x + z) - g x) ^ 2 := by
      rw [← integral_indicator hB_meas]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ B
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, hsupp x hx]
    rw [heq_set]
    have hpt_g : ∀ x : Space d, (g (x + z) - g x) ^ 2 ≤ ε / (12 * (volB + 1)) := by
      intro x
      have hd : dist (x + z) x < δ0 := by
        rw [dist_eq_norm, add_sub_cancel_left]; exact hz_lt_δ0
      have hdg := hδ0 hd
      rw [Real.dist_eq] at hdg
      have hsq : (g (x + z) - g x) ^ 2 ≤ (Real.sqrt (ε / (12 * (volB + 1)))) ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (g (x + z) - g x), hα_pos]) hdg.le
      rwa [Real.sq_sqrt (by positivity)] at hsq
    have : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin⟩
    have hmono := integral_mono hint2.integrableOn
      (integrable_const (ε / (12 * (volB + 1))) : Integrable _ (volume.restrict B)) hpt_g
    simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ] at hmono
    have hfin_le : volB * (ε / (12 * (volB + 1))) ≤ ε / 12 := by
      have hpos : 0 < 12 * (volB + 1) := by positivity
      rw [show volB * (ε / (12 * (volB + 1))) = (volB * ε) / (12 * (volB + 1)) by ring,
        div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 12)]
      nlinarith
    exact hmono.trans hfin_le
  linarith [hle_sum, hterm1, hterm3, hFg_sq, hterm2]

-- Section P3: Shifted normalized ContDiffBump mollifier

private def bumpIntegral {d : ℕ} (v0 : Space d) (r : ℝ) (hr : 0 < r) : ℝ :=
  ∫ z : Space d, (⟨r / 2, r, by positivity, by linarith⟩ : ContDiffBump v0) z

private lemma bumpIntegral_pos {d : ℕ} (v0 : Space d) (r : ℝ) (hr : 0 < r) :
    0 < bumpIntegral v0 r hr := by
  let b : ContDiffBump v0 := ⟨r / 2, r, by positivity, by linarith⟩
  have hb_int : Integrable b volume := b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hle : (∫ z in Metric.ball v0 (r / 2), (1 : ℝ)) ≤ ∫ z : Space d, b z := by
    have h1 : (∫ z in Metric.ball v0 (r / 2), (1 : ℝ)) ≤ ∫ z in Metric.ball v0 (r / 2), b z := by
      have : IsFiniteMeasure (volume.restrict (Metric.ball v0 (r / 2))) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact Metric.isBounded_ball.measure_lt_top⟩
      refine setIntegral_mono_on (integrable_const 1) hb_int.integrableOn
        Metric.isOpen_ball.measurableSet fun z hz => ?_
      rw [b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)]
    have h2 : (∫ z in Metric.ball v0 (r / 2), b z) ≤ ∫ z : Space d, b z :=
      setIntegral_le_integral hb_int (Filter.Eventually.of_forall fun z => b.nonneg)
    exact h1.trans h2
  have hball_pos : 0 < ∫ z in Metric.ball v0 (r / 2), (1 : ℝ) := by
    simp only [integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
    exact ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume ⟨v0, Metric.mem_ball_self (by positivity)⟩).ne'
      Metric.isBounded_ball.measure_lt_top.ne
  exact hball_pos.trans_le hle

private def shiftedKernel {d : ℕ} (v0 : Space d) (r : ℝ) (hr : 0 < r) : Space d → ℝ :=
  fun z => (bumpIntegral v0 r hr)⁻¹ *
    (⟨r / 2, r, by positivity, by linarith⟩ : ContDiffBump v0) z

private lemma shiftedKernel_contDiff {d : ℕ} (v0 : Space d) (r : ℝ) (hr : 0 < r) :
    ContDiff ℝ ∞ (shiftedKernel v0 r hr) :=
  contDiff_const.mul (⟨r / 2, r, by positivity, by linarith⟩ : ContDiffBump v0).contDiff

private lemma shiftedKernel_hasCompactSupport {d : ℕ} (v0 : Space d) (r : ℝ) (hr : 0 < r) :
    HasCompactSupport (shiftedKernel v0 r hr) :=
  (⟨r / 2, r, by positivity, by linarith⟩ : ContDiffBump v0).hasCompactSupport.mul_left

private lemma shiftedKernel_nonneg {d : ℕ} (v0 : Space d) (r : ℝ) (hr : 0 < r) (z : Space d) :
    0 ≤ shiftedKernel v0 r hr z :=
  mul_nonneg (inv_nonneg.mpr (bumpIntegral_pos v0 r hr).le)
    (⟨r / 2, r, by positivity, by linarith⟩ : ContDiffBump v0).nonneg

private lemma shiftedKernel_integral {d : ℕ} (v0 : Space d) (r : ℝ) (hr : 0 < r) :
    (∫ z : Space d, shiftedKernel v0 r hr z) = 1 := by
  unfold shiftedKernel
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (bumpIntegral_pos v0 r hr).ne'

private lemma shiftedKernel_integrable {d : ℕ} (v0 : Space d) (r : ℝ) (hr : 0 < r) :
    Integrable (shiftedKernel v0 r hr) volume :=
  (shiftedKernel_contDiff v0 r hr).continuous.integrable_of_hasCompactSupport
    (shiftedKernel_hasCompactSupport v0 r hr)

private lemma shiftedKernel_tsupport_subset {d : ℕ} (v0 : Space d) (r : ℝ) (hr : 0 < r) :
    tsupport (shiftedKernel v0 r hr) ⊆ Metric.closedBall v0 r := by
  let b : ContDiffBump v0 := ⟨r / 2, r, by positivity, by linarith⟩
  have hsupp : Function.support (shiftedKernel v0 r hr) ⊆ Metric.closedBall v0 r := by
    intro z hz
    have hbz : b z ≠ 0 := by
      intro h0
      apply hz
      show (bumpIntegral v0 r hr)⁻¹ * b z = 0
      rw [h0, mul_zero]
    have hmem : z ∈ Function.support b := hbz
    rw [b.support_eq] at hmem
    exact Metric.ball_subset_closedBall hmem
  exact closure_minimal hsupp Metric.isClosed_closedBall

private def shiftedMoll {d : ℕ} (Ω : Set (Space d)) (v0 : Space d) (r : ℝ) (hr : 0 < r)
    (w : Space d → ℝ) (x : Space d) : ℝ :=
  ∫ y in Ω, w y * shiftedKernel v0 r hr (y - x)

private lemma shiftedMoll_eq_conv {d : ℕ} {Ω : Set (Space d)} (hopen : IsOpen Ω)
    (v0 : Space d) (r : ℝ) (hr : 0 < r) (w : Space d → ℝ) (x : Space d) :
    shiftedMoll Ω v0 r hr w x = ∫ z : Space d, Ω.indicator w (x + z) * shiftedKernel v0 r hr z := by
  unfold shiftedMoll
  rw [← integral_indicator hopen.measurableSet]
  have h1 : (fun y => Ω.indicator (fun y => w y * shiftedKernel v0 r hr (y - x)) y) =
      fun y => Ω.indicator w y * shiftedKernel v0 r hr (y - x) := by
    ext y
    by_cases hy : y ∈ Ω <;> simp [Set.indicator, hy]
  rw [h1]
  rw [← integral_add_left_eq_self (fun y => Ω.indicator w y * shiftedKernel v0 r hr (y - x)) x]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp [add_sub_cancel_left]

private lemma shiftedMoll_hasFDerivAt {d : ℕ} {Ω : Set (Space d)}
    (hbdd : Bornology.IsBounded Ω) (v0 : Space d) (r : ℝ) (hr : 0 < r)
    {w : Space d → ℝ} (hw : MemLp w 2 (volume.restrict Ω)) (x0 : Space d) :
    HasFDerivAt (shiftedMoll Ω v0 r hr w)
      (∫ y in Ω, (-w y) • fderiv ℝ (shiftedKernel v0 r hr) (y - x0)) x0 := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  let K := shiftedKernel v0 r hr
  have hK_c1 : ContDiff ℝ 1 K := (shiftedKernel_contDiff v0 r hr).of_le (by simp)
  have hK_cont : Continuous K := hK_c1.continuous
  have hfd_cont : Continuous (fderiv ℝ K) := hK_c1.continuous_fderiv one_ne_zero
  have hfd_supp : HasCompactSupport (fderiv ℝ K) :=
    (shiftedKernel_hasCompactSupport v0 r hr).fderiv ℝ
  have hbound_K : ∃ M : ℝ, 0 ≤ M ∧ ∀ z : Space d, ‖fderiv ℝ K z‖ ≤ M := by
    obtain ⟨M, hM⟩ := hfd_supp.exists_bound_of_continuous hfd_cont
    exact ⟨max M 0, le_max_right _ _, fun z => (hM z).trans (le_max_left _ _)⟩
  obtain ⟨M, hM_nn, hM⟩ := hbound_K
  let F : Space d → Space d → ℝ := fun x y => w y * K (y - x)
  let F' : Space d → Space d → Space d →L[ℝ] ℝ := fun x y => (-w y) • fderiv ℝ K (y - x)
  have hF_meas : ∀ x : Space d, AEStronglyMeasurable (F x) (volume.restrict Ω) := fun x =>
    hw.aestronglyMeasurable.mul
      (hK_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hF_int : Integrable (F x0) (volume.restrict Ω) := by
    obtain ⟨B0, hB0⟩ := (shiftedKernel_hasCompactSupport v0 r hr).exists_bound_of_continuous hK_cont
    refine ((hw.integrable one_le_two).norm.const_mul (max B0 0)).mono' (hF_meas x0)
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_mul]
    calc ‖w y‖ * ‖K (y - x0)‖ ≤ ‖w y‖ * max B0 0 :=
          mul_le_mul_of_nonneg_left ((hB0 _).trans (le_max_left _ _)) (norm_nonneg _)
      _ = max B0 0 * ‖w y‖ := mul_comm _ _
  have hF'_meas : AEStronglyMeasurable (F' x0) (volume.restrict Ω) :=
    (hw.aestronglyMeasurable.neg).smul
      (hfd_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
  have hF'_bound : ∀ (y : Space d) (x : Space d), ‖F' x y‖ ≤ M * ‖w y‖ := by
    intro y x
    dsimp only [F']
    rw [norm_smul, norm_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  have hbound_int : Integrable (fun y => M * ‖w y‖) (volume.restrict Ω) :=
    (hw.integrable one_le_two).norm.const_mul M
  have hderiv : ∀ (y : Space d) (x : Space d), HasFDerivAt (fun x' => F x' y) (F' x y) x := by
    intro y x
    have hsub : HasFDerivAt (fun x' : Space d => y - x') (-ContinuousLinearMap.id ℝ (Space d)) x := by
      simpa using (hasFDerivAt_const y x).fun_sub (hasFDerivAt_id (𝕜 := ℝ) x)
    have hK_d : HasFDerivAt K (fderiv ℝ K (y - x)) (y - x) :=
      (hK_c1.differentiable one_ne_zero (y - x)).hasFDerivAt
    have hcomp := hK_d.comp x hsub
    have hmul := hcomp.const_mul (w y)
    have hF'eq : w y • (fderiv ℝ K (y - x)).comp (-ContinuousLinearMap.id ℝ (Space d)) = F' x y := by
      ext h; simp [F']
    rw [← hF'eq]
    exact hmul
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Metric.ball x0 1)
    (Metric.ball_mem_nhds x0 one_pos)
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
    (Filter.Eventually.of_forall fun y x _ => hF'_bound y x) hbound_int
    (Filter.Eventually.of_forall fun y x _ => hderiv y x)

private lemma shiftedMoll_coordDeriv_eq {d : ℕ} {Ω : Set (Space d)}
    (_hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω) (v0 : Space d) (r : ℝ) (hr : 0 < r)
    {w dw : Space d → ℝ} (hw : MemLp w 2 (volume.restrict Ω))
    {j : Fin d} (hweak : IsWeakPartial Ω j w dw)
    {x : Space d} (hx : Metric.closedBall (x + v0) r ⊆ Ω) :
    coordinateDerivative j (shiftedMoll Ω v0 r hr w) x = shiftedMoll Ω v0 r hr dw x := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  let K := shiftedKernel v0 r hr
  have hK_c1 : ContDiff ℝ 1 K := (shiftedKernel_contDiff v0 r hr).of_le (by simp)
  have hfd_cont : Continuous (fderiv ℝ K) := hK_c1.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := (shiftedKernel_hasCompactSupport v0 r hr).fderiv ℝ |>.exists_bound_of_continuous hfd_cont
  have hF'_int : Integrable (fun y => (-w y) • fderiv ℝ K (y - x)) (volume.restrict Ω) := by
    have hmeas : AEStronglyMeasurable (fun y => (-w y) • fderiv ℝ K (y - x)) (volume.restrict Ω) :=
      (hw.aestronglyMeasurable.neg).smul
        (hfd_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
    refine ((hw.integrable one_le_two).norm.const_mul (max M 0)).mono' hmeas
      (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_smul, norm_neg]
    calc ‖w y‖ * ‖fderiv ℝ K (y - x)‖ ≤ ‖w y‖ * max M 0 :=
          mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left _ _)) (norm_nonneg _)
      _ = max M 0 * ‖w y‖ := mul_comm _ _
  have hfd := shiftedMoll_hasFDerivAt hbdd v0 r hr hw x
  unfold coordinateDerivative
  rw [hfd.fderiv]
  have heval := ContinuousLinearMap.integral_apply hF'_int (EuclideanSpace.single j (1 : ℝ))
  rw [heval]
  let φ : Space d → ℝ := fun y => K (y - x)
  have hφ_smooth : ContDiff ℝ ∞ φ :=
    (shiftedKernel_contDiff v0 r hr).comp (contDiff_id.sub contDiff_const)
  have hφ_supp : HasCompactSupport φ :=
    (shiftedKernel_hasCompactSupport v0 r hr).comp_homeomorph (Homeomorph.subRight x)
  have hφ_tsupp : tsupport φ ⊆ Ω := by
    have hsupp : Function.support φ ⊆ Metric.closedBall (x + v0) r := by
      intro y hy
      have hy' : y - x ∈ tsupport K := subset_tsupport K hy
      have hball := shiftedKernel_tsupport_subset v0 r hr hy'
      rw [Metric.mem_closedBall, dist_eq_norm] at hball ⊢
      have heq : y - (x + v0) = (y - x) - v0 := by abel
      rw [heq]; exact hball
    exact (closure_minimal hsupp Metric.isClosed_closedBall).trans hx
  have hφ_cd : ∀ y : Space d, coordinateDerivative j φ y =
      fderiv ℝ K (y - x) (EuclideanSpace.single j (1 : ℝ)) := by
    intro y
    have hsub : HasFDerivAt (fun y' : Space d => y' - x) (ContinuousLinearMap.id ℝ (Space d)) y := by
      simpa using (hasFDerivAt_id (𝕜 := ℝ) y).fun_sub (hasFDerivAt_const x y)
    have hKd : HasFDerivAt K (fderiv ℝ K (y - x)) (y - x) :=
      (hK_c1.differentiable one_ne_zero (y - x)).hasFDerivAt
    have hcomp : HasFDerivAt φ (fderiv ℝ K (y - x)) y := by
      simpa [φ, Function.comp_def] using hKd.comp y hsub
    unfold coordinateDerivative
    rw [hcomp.fderiv]
  have hw_eq := hweak φ hφ_smooth hφ_supp hφ_tsupp
  have hlhs : (∫ y in Ω, ((-w y) • fderiv ℝ K (y - x)) (EuclideanSpace.single j (1 : ℝ))) =
      -(∫ y in Ω, w y * coordinateDerivative j φ y) := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    rw [hφ_cd y]; simp
  rw [hlhs, hw_eq, neg_neg]
  rfl

private lemma shiftedMoll_coordDeriv_continuous {d : ℕ} {Ω : Set (Space d)}
    (hbdd : Bornology.IsBounded Ω) (v0 : Space d) (r : ℝ) (hr : 0 < r)
    {w : Space d → ℝ} (hw : MemLp w 2 (volume.restrict Ω)) (j : Fin d) :
    Continuous (coordinateDerivative j (shiftedMoll Ω v0 r hr w)) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]; exact hbdd.measure_lt_top⟩
  let K := shiftedKernel v0 r hr
  have hK_c1 : ContDiff ℝ 1 K := (shiftedKernel_contDiff v0 r hr).of_le (by simp)
  have hfd_cont : Continuous (fderiv ℝ K) := hK_c1.continuous_fderiv one_ne_zero
  obtain ⟨M, hM⟩ := ((shiftedKernel_hasCompactSupport v0 r hr).fderiv ℝ).exists_bound_of_continuous hfd_cont
  have hcd_eq : coordinateDerivative j (shiftedMoll Ω v0 r hr w) =
      fun x => ∫ y in Ω, (-w y) * fderiv ℝ K (y - x) (EuclideanSpace.single j (1 : ℝ)) := by
    ext x
    have hF'_int : Integrable (fun y => (-w y) • fderiv ℝ K (y - x)) (volume.restrict Ω) := by
      have hmeas : AEStronglyMeasurable (fun y => (-w y) • fderiv ℝ K (y - x)) (volume.restrict Ω) :=
        (hw.aestronglyMeasurable.neg).smul
          (hfd_cont.comp (continuous_id.sub continuous_const)).aestronglyMeasurable
      refine ((hw.integrable one_le_two).norm.const_mul (max M 0)).mono' hmeas
        (Filter.Eventually.of_forall fun y => ?_)
      rw [norm_smul, norm_neg]
      calc ‖w y‖ * ‖fderiv ℝ K (y - x)‖ ≤ ‖w y‖ * max M 0 :=
            mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left _ _)) (norm_nonneg _)
        _ = max M 0 * ‖w y‖ := mul_comm _ _
    have hfd := shiftedMoll_hasFDerivAt hbdd v0 r hr hw x
    unfold coordinateDerivative
    rw [hfd.fderiv, ContinuousLinearMap.integral_apply hF'_int]
    rfl
  rw [hcd_eq]
  refine continuous_of_dominated
    (bound := fun y => max M 0 * ‖w y‖)
    (fun x => (hw.aestronglyMeasurable.neg).mul
      (((hfd_cont.clm_apply continuous_const).comp (continuous_id.sub continuous_const)).aestronglyMeasurable))
    (fun x => Filter.Eventually.of_forall fun y => ?_)
    ((hw.integrable one_le_two).norm.const_mul (max M 0))
    (Filter.Eventually.of_forall fun y =>
      continuous_const.mul ((hfd_cont.clm_apply continuous_const).comp (continuous_const.sub continuous_id)))
  rw [norm_mul, norm_neg]
  have hej : ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 := by simp
  have hclm : ‖fderiv ℝ K (y - x) (EuclideanSpace.single j (1 : ℝ))‖ ≤ max M 0 := by
    calc ‖fderiv ℝ K (y - x) (EuclideanSpace.single j (1 : ℝ))‖
        ≤ ‖fderiv ℝ K (y - x)‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℝ K (y - x)‖ := by rw [hej, mul_one]
      _ ≤ max M 0 := (hM _).trans (le_max_left _ _)
  calc ‖w y‖ * ‖fderiv ℝ K (y - x) (EuclideanSpace.single j (1 : ℝ))‖
      ≤ ‖w y‖ * max M 0 := mul_le_mul_of_nonneg_left hclm (norm_nonneg _)
    _ = max M 0 * ‖w y‖ := mul_comm _ _

private lemma shiftedMoll_sq_le_conv {d : ℕ} (v0 : Space d) (r : ℝ) (hr : 0 < r)
    {G : Space d → ℝ} (hG : MemLp G 2 volume) (x : Space d) :
    (∫ z : Space d, G (x + z) * shiftedKernel v0 r hr z) ^ 2 ≤
      ∫ z : Space d, (G (x + z)) ^ 2 * shiftedKernel v0 r hr z := by
  let K := shiftedKernel v0 r hr
  have hK_cont : Continuous K := (shiftedKernel_contDiff v0 r hr).continuous
  obtain ⟨B, hB⟩ := (shiftedKernel_hasCompactSupport v0 r hr).exists_bound_of_continuous hK_cont
  have hK_memLp : MemLp K 2 volume := hK_cont.memLp_of_hasCompactSupport (shiftedKernel_hasCompactSupport v0 r hr)
  have hGx : MemLp (fun z => G (x + z)) 2 volume :=
    hG.comp_measurePreserving (measurePreserving_add_left volume x)
  have hint1 : Integrable (fun z => G (x + z) * K z) volume := hGx.integrable_mul hK_memLp
  have hint2 : Integrable (fun z => (G (x + z)) ^ 2 * K z) volume := by
    refine (hGx.integrable_sq.const_mul (max B 0)).mono'
      ((hGx.aestronglyMeasurable.pow 2).mul hK_cont.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
    calc (G (x + z)) ^ 2 * ‖K z‖ ≤ (G (x + z)) ^ 2 * max B 0 :=
          mul_le_mul_of_nonneg_left ((hB z).trans (le_max_left _ _)) (sq_nonneg _)
      _ = max B 0 * (G (x + z)) ^ 2 := mul_comm _ _
  have hintK : Integrable K volume := shiftedKernel_integrable v0 r hr
  set c : ℝ := ∫ z : Space d, G (x + z) * K z
  have hnn : 0 ≤ ∫ z : Space d, (G (x + z) - c) ^ 2 * K z :=
    integral_nonneg fun z => mul_nonneg (sq_nonneg _) (shiftedKernel_nonneg v0 r hr z)
  have hexp : (fun z => (G (x + z) - c) ^ 2 * K z) =
      fun z => (G (x + z)) ^ 2 * K z - (2 * c) * (G (x + z) * K z) + c ^ 2 * K z := by
    ext z; ring
  rw [hexp] at hnn
  have h12 : Integrable (fun z => (G (x + z)) ^ 2 * K z - (2 * c) * (G (x + z) * K z)) volume :=
    hint2.sub (hint1.const_mul (2 * c))
  rw [integral_add h12 (hintK.const_mul (c ^ 2)),
    integral_sub hint2 (hint1.const_mul (2 * c)),
    integral_const_mul, integral_const_mul, shiftedKernel_integral v0 r hr] at hnn
  nlinarith

private lemma aestronglyMeasurable_comp_add_prod {d : ℕ} {G : Space d → ℝ}
    (hG : AEStronglyMeasurable G volume) :
    AEStronglyMeasurable (fun p : Space d × Space d => G (p.1 + p.2)) (volume.prod volume) := by
  let G0 := hG.mk G
  have hG0_sm : StronglyMeasurable (fun p : Space d × Space d => G0 (p.1 + p.2)) :=
    hG.stronglyMeasurable_mk.comp_measurable measurable_add
  have hnull : volume {y : Space d | G y ≠ G0 y} = 0 :=
    ae_iff.mp hG.ae_eq_mk
  obtain ⟨N, hsubN, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null hnull
  let S : Set (Space d × Space d) := {p | p.1 + p.2 ∈ N}
  have hS_meas : MeasurableSet S := measurable_add hN_meas
  have hS_zero : (volume.prod volume) S = 0 := by
    rw [Measure.prod_apply_symm hS_meas]
    have hslice : ∀ z : Space d, volume ((fun x : Space d => (x, z)) ⁻¹' S) = 0 := by
      intro z
      have heq : ((fun x : Space d => (x, z)) ⁻¹' S) = (fun x : Space d => x + z) ⁻¹' N := rfl
      rw [heq, (measurePreserving_add_right volume z).measure_preimage hN_meas.nullMeasurableSet]
      exact hN_zero
    simp [hslice]
  refine hG0_sm.aestronglyMeasurable.congr ?_
  rw [EventuallyEq, ae_iff]
  refine measure_mono_null (fun p hp => ?_) hS_zero
  exact hsubN (Ne.symm hp)

private lemma shiftedMoll_l2_le {d : ℕ} {Ω U : Set (Space d)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (v0 : Space d) (r : ℝ) (hr : 0 < r)
    {g : Space d → ℝ} (hg : MemLp g 2 (volume.restrict Ω)) :
    (∫ x in U, (shiftedMoll Ω v0 r hr g x) ^ 2) ≤ ∫ y in Ω, (g y) ^ 2 := by
  let K := shiftedKernel v0 r hr
  let G : Space d → ℝ := Ω.indicator g
  have hG_memLp : MemLp G 2 volume := (memLp_indicator_iff_restrict hopen.measurableSet).mpr hg
  have hK_cont : Continuous K := (shiftedKernel_contDiff v0 r hr).continuous
  have hK_int : Integrable K volume := shiftedKernel_integrable v0 r hr
  have hprod_meas : AEStronglyMeasurable
      (fun p : Space d × Space d => (G (p.1 + p.2)) ^ 2 * K p.2) (volume.prod volume) :=
    ((aestronglyMeasurable_comp_add_prod hG_memLp.aestronglyMeasurable).pow 2).mul
      (hK_cont.comp continuous_snd).aestronglyMeasurable
  have hprod_int : Integrable
      (fun p : Space d × Space d => (G (p.1 + p.2)) ^ 2 * K p.2) (volume.prod volume) := by
    rw [integrable_prod_iff' hprod_meas]
    constructor
    · refine Filter.Eventually.of_forall fun z => ?_
      have hGz : MemLp (fun x => G (x + z)) 2 volume :=
        hG_memLp.comp_measurePreserving (measurePreserving_add_right volume z)
      exact hGz.integrable_sq.mul_const (K z)
    · have heq : (fun z : Space d => ∫ x : Space d, ‖(G (x + z)) ^ 2 * K z‖) =
          fun z => (∫ x : Space d, (G x) ^ 2) * K z := by
        ext z
        have hnn : ∀ x : Space d, ‖(G (x + z)) ^ 2 * K z‖ = (G (x + z)) ^ 2 * K z := fun x =>
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (shiftedKernel_nonneg v0 r hr z))
        simp_rw [hnn, integral_mul_const]
        rw [integral_add_right_eq_self (fun x => (G x) ^ 2) z]
      rw [heq]
      exact hK_int.const_mul _
  have hF_int : Integrable (fun x : Space d => ∫ z : Space d, (G (x + z)) ^ 2 * K z) volume :=
    hprod_int.integral_prod_left
  have hswap : (∫ x : Space d, ∫ z : Space d, (G (x + z)) ^ 2 * K z) = ∫ y in Ω, (g y) ^ 2 := by
    rw [integral_integral_swap hprod_int]
    have hinner : (fun z : Space d => ∫ x : Space d, (G (x + z)) ^ 2 * K z) =
        fun z => (∫ x : Space d, (G x) ^ 2) * K z := by
      ext z
      rw [integral_mul_const, integral_add_right_eq_self (fun x => (G x) ^ 2) z]
    rw [hinner, integral_const_mul, shiftedKernel_integral v0 r hr, mul_one]
    have hGsq : (fun x => (G x) ^ 2) = Ω.indicator (fun x => (g x) ^ 2) := by
      ext x; by_cases hx : x ∈ Ω <;> simp [G, Set.indicator, hx]
    rw [hGsq, integral_indicator hopen.measurableSet]
  have hmoll_cont : Continuous (shiftedMoll Ω v0 r hr g) :=
    continuous_iff_continuousAt.mpr fun x => (shiftedMoll_hasFDerivAt hbdd v0 r hr hg x).continuousAt
  have hmoll_int : Integrable (fun x : Space d => (shiftedMoll Ω v0 r hr g x) ^ 2) volume := by
    refine hF_int.mono' (hmoll_cont.aestronglyMeasurable.pow 2) (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), shiftedMoll_eq_conv hopen v0 r hr g x]
    exact shiftedMoll_sq_le_conv v0 r hr hG_memLp x
  calc
    (∫ x in U, (shiftedMoll Ω v0 r hr g x) ^ 2)
        ≤ ∫ x : Space d, (shiftedMoll Ω v0 r hr g x) ^ 2 :=
          setIntegral_le_integral hmoll_int (Filter.Eventually.of_forall fun x => sq_nonneg _)
    _ ≤ ∫ x : Space d, ∫ z : Space d, (G (x + z)) ^ 2 * K z := by
          refine integral_mono hmoll_int hF_int fun x => ?_
          rw [shiftedMoll_eq_conv hopen v0 r hr g x]
          exact shiftedMoll_sq_le_conv v0 r hr hG_memLp x
    _ = ∫ y in Ω, (g y) ^ 2 := hswap

private lemma shiftedMoll_sub_sq_le_conv {d : ℕ} {Ω : Set (Space d)} (hopen : IsOpen Ω)
    (v0 : Space d) (r : ℝ) (hr : 0 < r)
    {w : Space d → ℝ} (hw : MemLp w 2 (volume.restrict Ω)) (x : Space d) :
    (shiftedMoll Ω v0 r hr w x - Ω.indicator w x) ^ 2 ≤
      ∫ z : Space d, (Ω.indicator w (x + z) - Ω.indicator w x) ^ 2 * shiftedKernel v0 r hr z := by
  let K := shiftedKernel v0 r hr
  let G : Space d → ℝ := Ω.indicator w
  have hG_memLp : MemLp G 2 volume := (memLp_indicator_iff_restrict hopen.measurableSet).mpr hw
  have hK_cont : Continuous K := (shiftedKernel_contDiff v0 r hr).continuous
  have hK_int : Integrable K volume := shiftedKernel_integrable v0 r hr
  have hK_memLp : MemLp K 2 volume :=
    hK_cont.memLp_of_hasCompactSupport (shiftedKernel_hasCompactSupport v0 r hr)
  have hGx : MemLp (fun z => G (x + z)) 2 volume :=
    hG_memLp.comp_measurePreserving (measurePreserving_add_left volume x)
  have hdiff_eq : shiftedMoll Ω v0 r hr w x - G x =
      ∫ z : Space d, (G (x + z) - G x) * K z := by
    rw [shiftedMoll_eq_conv hopen v0 r hr w x]
    have h1 : Integrable (fun z => G (x + z) * K z) volume := hGx.integrable_mul hK_memLp
    have h2 : Integrable (fun z => G x * K z) volume := hK_int.const_mul (G x)
    have hsub : (fun z => (G (x + z) - G x) * K z) = fun z => G (x + z) * K z - G x * K z := by
      ext z; ring
    rw [hsub, integral_sub h1 h2, integral_const_mul, shiftedKernel_integral v0 r hr, mul_one]
  rw [hdiff_eq]
  obtain ⟨B, hB⟩ := (shiftedKernel_hasCompactSupport v0 r hr).exists_bound_of_continuous hK_cont
  have hint1 : Integrable (fun z => (G (x + z) - G x) * K z) volume := by
    have heq : (fun z => (G (x + z) - G x) * K z) = fun z => G (x + z) * K z - G x * K z := by
      ext z; ring
    rw [heq]; exact (hGx.integrable_mul hK_memLp).sub (hK_int.const_mul (G x))
  have hint2 : Integrable (fun z => (G (x + z) - G x) ^ 2 * K z) volume := by
    have heq : (fun z => (G (x + z) - G x) ^ 2 * K z) =
        fun z => (G (x + z)) ^ 2 * K z - (2 * G x) * (G (x + z) * K z) + (G x) ^ 2 * K z := by
      ext z; ring
    rw [heq]
    have hsqK : Integrable (fun z => (G (x + z)) ^ 2 * K z) volume := by
      refine (hGx.integrable_sq.const_mul (max B 0)).mono'
        ((hGx.aestronglyMeasurable.pow 2).mul hK_cont.aestronglyMeasurable)
        (Filter.Eventually.of_forall fun z => ?_)
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg _)]
      calc (G (x + z)) ^ 2 * ‖K z‖ ≤ (G (x + z)) ^ 2 * max B 0 :=
            mul_le_mul_of_nonneg_left ((hB z).trans (le_max_left _ _)) (sq_nonneg _)
        _ = max B 0 * (G (x + z)) ^ 2 := mul_comm _ _
    exact (hsqK.sub ((hGx.integrable_mul hK_memLp).const_mul _)).add (hK_int.const_mul _)
  set c : ℝ := ∫ z : Space d, (G (x + z) - G x) * K z
  have hnn : 0 ≤ ∫ z : Space d, ((G (x + z) - G x) - c) ^ 2 * K z :=
    integral_nonneg fun z => mul_nonneg (sq_nonneg _) (shiftedKernel_nonneg v0 r hr z)
  have hexp : (fun z => ((G (x + z) - G x) - c) ^ 2 * K z) =
      fun z => (G (x + z) - G x) ^ 2 * K z - (2 * c) * ((G (x + z) - G x) * K z) + c ^ 2 * K z := by
    ext z; ring
  rw [hexp] at hnn
  have h12 : Integrable (fun z => (G (x + z) - G x) ^ 2 * K z - (2 * c) * ((G (x + z) - G x) * K z)) volume :=
    hint2.sub (hint1.const_mul (2 * c))
  rw [integral_add h12 (hK_int.const_mul (c ^ 2)), integral_sub hint2 (hint1.const_mul (2 * c)),
    integral_const_mul, integral_const_mul, shiftedKernel_integral v0 r hr] at hnn
  nlinarith

private lemma shiftedMoll_l2_sub_le {d : ℕ} {Ω U : Set (Space d)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (hU : U ⊆ Ω) (hU_meas : MeasurableSet U)
    (v0 : Space d) (r : ℝ) (hr : 0 < r)
    {w : Space d → ℝ} (hw : MemLp w 2 (volume.restrict Ω))
    {η : ℝ} (hη : ∀ z ∈ Metric.closedBall v0 r,
      (∫ x : Space d, (Ω.indicator w (x + z) - Ω.indicator w x) ^ 2) ≤ η) :
    (∫ x in U, (shiftedMoll Ω v0 r hr w x - w x) ^ 2) ≤ η := by
  let K := shiftedKernel v0 r hr
  let G : Space d → ℝ := Ω.indicator w
  have hG_memLp : MemLp G 2 volume := (memLp_indicator_iff_restrict hopen.measurableSet).mpr hw
  have hK_cont : Continuous K := (shiftedKernel_contDiff v0 r hr).continuous
  have hK_int : Integrable K volume := shiftedKernel_integrable v0 r hr
  have hpt_sub : ∀ x : Space d, (shiftedMoll Ω v0 r hr w x - G x) ^ 2 ≤
      ∫ z : Space d, (G (x + z) - G x) ^ 2 * K z :=
    fun x => shiftedMoll_sub_sq_le_conv hopen v0 r hr hw x
  have hprod_meas : AEStronglyMeasurable
      (fun p : Space d × Space d => (G (p.1 + p.2) - G p.1) ^ 2 * K p.2) (volume.prod volume) :=
    (((aestronglyMeasurable_comp_add_prod hG_memLp.aestronglyMeasurable).sub
      hG_memLp.aestronglyMeasurable.comp_fst).pow 2).mul
      (hK_cont.comp continuous_snd).aestronglyMeasurable
  have hprod_int : Integrable
      (fun p : Space d × Space d => (G (p.1 + p.2) - G p.1) ^ 2 * K p.2) (volume.prod volume) := by
    rw [integrable_prod_iff' hprod_meas]
    constructor
    · refine Filter.Eventually.of_forall fun z => ?_
      have hGz : MemLp (fun x => G (x + z)) 2 volume :=
        hG_memLp.comp_measurePreserving (measurePreserving_add_right volume z)
      exact (hGz.sub hG_memLp).integrable_sq.mul_const (K z)
    · have hbound : ∀ z : Space d,
          ‖∫ x : Space d, ‖(G (x + z) - G x) ^ 2 * K z‖‖ ≤ (4 * ∫ x : Space d, (G x) ^ 2) * K z := by
        intro z
        have hnn : ∀ x : Space d, ‖(G (x + z) - G x) ^ 2 * K z‖ = (G (x + z) - G x) ^ 2 * K z := fun x =>
          Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (shiftedKernel_nonneg v0 r hr z))
        simp_rw [hnn, integral_mul_const]
        have hI_nn : 0 ≤ ∫ x : Space d, (G (x + z) - G x) ^ 2 := integral_nonneg fun x => sq_nonneg _
        rw [Real.norm_of_nonneg (mul_nonneg hI_nn (shiftedKernel_nonneg v0 r hr z))]
        refine mul_le_mul_of_nonneg_right ?_ (shiftedKernel_nonneg v0 r hr z)
        have hGz : MemLp (fun x => G (x + z)) 2 volume :=
          hG_memLp.comp_measurePreserving (measurePreserving_add_right volume z)
        have hint_sub : Integrable (fun x => (G (x + z) - G x) ^ 2) volume :=
          (hGz.sub hG_memLp).integrable_sq
        have hint22 : Integrable (fun x => 2 * (G (x + z)) ^ 2 + 2 * (G x) ^ 2) volume :=
          (hGz.integrable_sq.const_mul 2).add (hG_memLp.integrable_sq.const_mul 2)
        have hle := integral_mono hint_sub hint22
          (fun x => by nlinarith [sq_nonneg (G (x + z) + G x)])
        rw [integral_add (hGz.integrable_sq.const_mul 2) (hG_memLp.integrable_sq.const_mul 2),
          integral_const_mul, integral_const_mul,
          integral_add_right_eq_self (fun x => (G x) ^ 2) z] at hle
        linarith
      have hmeas_z : AEStronglyMeasurable
          (fun z : Space d => ∫ x : Space d, ‖(G (x + z) - G x) ^ 2 * K z‖) volume := by
        have hswap := (hprod_meas.norm.comp_measurePreserving Measure.measurePreserving_swap).integral_prod_right'
        exact hswap
      refine (hK_int.const_mul (4 * ∫ x : Space d, (G x) ^ 2)).mono' hmeas_z
        (Filter.Eventually.of_forall hbound)
  have hF_int : Integrable (fun x : Space d => ∫ z : Space d, (G (x + z) - G x) ^ 2 * K z) volume :=
    hprod_int.integral_prod_left
  have hmoll_cont : Continuous (shiftedMoll Ω v0 r hr w) :=
    continuous_iff_continuousAt.mpr fun x => (shiftedMoll_hasFDerivAt hbdd v0 r hr hw x).continuousAt
  have hsub_int : Integrable (fun x : Space d => (shiftedMoll Ω v0 r hr w x - G x) ^ 2) volume :=
    hF_int.mono' ((hmoll_cont.aestronglyMeasurable.sub hG_memLp.aestronglyMeasurable).pow 2)
      (Filter.Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt_sub x)
  have hU_eq : (∫ x in U, (shiftedMoll Ω v0 r hr w x - w x) ^ 2) =
      ∫ x in U, (shiftedMoll Ω v0 r hr w x - G x) ^ 2 :=
    setIntegral_congr_fun hU_meas fun x hx => by simp [G, Set.indicator_of_mem (hU hx)]
  have hswap : (∫ x : Space d, ∫ z : Space d, (G (x + z) - G x) ^ 2 * K z) ≤ η := by
    rw [integral_integral_swap hprod_int]
    have hinner : (fun z : Space d => ∫ x : Space d, (G (x + z) - G x) ^ 2 * K z) =
        fun z => (∫ x : Space d, (G (x + z) - G x) ^ 2) * K z := by
      ext z; exact integral_mul_const _ _
    rw [hinner]
    have hmono : (∫ z : Space d, (∫ x : Space d, (G (x + z) - G x) ^ 2) * K z) ≤
        ∫ z : Space d, η * K z := by
      refine integral_mono ?_ (hK_int.const_mul η) fun z => ?_
      · have := hprod_int.integral_prod_right
        simpa [hinner] using this
      · by_cases hz : z ∈ Metric.closedBall v0 r
        · exact mul_le_mul_of_nonneg_right (hη z hz) (shiftedKernel_nonneg v0 r hr z)
        · have hKz : K z = 0 := by
            by_contra hne
            exact hz (shiftedKernel_tsupport_subset v0 r hr (subset_tsupport K hne))
          simp [hKz]
    rw [integral_const_mul, shiftedKernel_integral v0 r hr, mul_one] at hmono
    exact hmono
  calc
    (∫ x in U, (shiftedMoll Ω v0 r hr w x - w x) ^ 2)
        = ∫ x in U, (shiftedMoll Ω v0 r hr w x - G x) ^ 2 := hU_eq
    _ ≤ ∫ x : Space d, (shiftedMoll Ω v0 r hr w x - G x) ^ 2 :=
          setIntegral_le_integral hsub_int (Filter.Eventually.of_forall fun x => sq_nonneg _)
    _ ≤ ∫ x : Space d, ∫ z : Space d, (G (x + z) - G x) ^ 2 * K z :=
          integral_mono hsub_int hF_int hpt_sub
    _ ≤ η := hswap

-- Section P4: Variance helpers, Fubini along coordinates, and Box Poincare

private def setAvg {d : ℕ} (V : Set (Space d)) (w : Space d → ℝ) : ℝ :=
  (volume V).toReal⁻¹ * ∫ x in V, w x

private lemma variance_le_const {d : ℕ} {V : Set (Space d)} (hV_fin : volume V < ⊤)
    {w : Space d → ℝ} (hw : MemLp w 2 (volume.restrict V)) (c : ℝ) :
    (∫ x in V, (w x - setAvg V w) ^ 2) ≤ ∫ x in V, (w x - c) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict V) := ⟨by rw [Measure.restrict_apply_univ]; exact hV_fin⟩
  set volV : ℝ := (volume V).toReal
  by_cases hvol0 : volV = 0
  · have hV0 : volume V = 0 := by
      by_contra hne
      exact (ENNReal.toReal_pos hne hV_fin.ne).ne' hvol0
    simp [Measure.restrict_eq_zero.mpr hV0]
  · have hvol_pos : 0 < volV := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hvol0)
    set m : ℝ := setAvg V w
    have hw_int : Integrable w (volume.restrict V) := hw.integrable one_le_two
    have hw_sq : Integrable (fun x => (w x - m) ^ 2) (volume.restrict V) :=
      (hw.sub (memLp_const m)).integrable_sq
    have hw_sub : Integrable (fun x => w x - m) (volume.restrict V) :=
      hw_int.sub (integrable_const m)
    have hmean0 : (∫ x in V, (w x - m)) = 0 := by
      rw [integral_sub hw_int (integrable_const m)]
      simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
      have hvol_ne : (volume V).toReal ≠ 0 := hvol0
      dsimp only [m, setAvg]
      field_simp [hvol_ne]
      ring
    have hexp : (fun x => (w x - c) ^ 2) =
        fun x => (w x - m) ^ 2 + (2 * (m - c)) * (w x - m) + (m - c) ^ 2 := by
      ext x; ring
    rw [hexp]
    have h12 : Integrable (fun x => (w x - m) ^ 2 + (2 * (m - c)) * (w x - m)) (volume.restrict V) :=
      hw_sq.add (hw_sub.const_mul _)
    rw [integral_add h12 (integrable_const _), integral_add hw_sq (hw_sub.const_mul _),
      integral_const_mul, hmean0, mul_zero, add_zero]
    have hnn : 0 ≤ ∫ _x in V, (m - c) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    linarith

private lemma variance_eq_half_double_integral {d : ℕ} {V : Set (Space d)}
    (hV_fin : volume V < ⊤) {u : Space d → ℝ} (hu : MemLp u 2 (volume.restrict V)) :
    2 * (volume V).toReal * (∫ x in V, (u x - setAvg V u) ^ 2) =
      ∫ x in V, ∫ y in V, (u x - u y) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict V) := ⟨by rw [Measure.restrict_apply_univ]; exact hV_fin⟩
  set volV : ℝ := (volume V).toReal
  by_cases hvol0 : volV = 0
  · have hV0 : volume V = 0 := by
      by_contra hne
      exact (ENNReal.toReal_pos hne hV_fin.ne).ne' hvol0
    simp [volV, hvol0, Measure.restrict_eq_zero.mpr hV0]
  · set m : ℝ := setAvg V u
    have hu_int : Integrable u (volume.restrict V) := hu.integrable one_le_two
    have hu_sq : Integrable (fun x => (u x - m) ^ 2) (volume.restrict V) :=
      (hu.sub (memLp_const m)).integrable_sq
    have hu_sub : Integrable (fun y => u y - m) (volume.restrict V) :=
      hu_int.sub (integrable_const m)
    have hmean0 : (∫ y in V, (u y - m)) = 0 := by
      rw [integral_sub hu_int (integrable_const m)]
      simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
      have hvol_ne : (volume V).toReal ≠ 0 := hvol0
      dsimp only [m, setAvg]
      field_simp [hvol_ne]
      ring
    have hinner : ∀ x : Space d, (∫ y in V, (u x - u y) ^ 2) =
        volV * (u x - m) ^ 2 + ∫ y in V, (u y - m) ^ 2 := by
      intro x
      have hexp : (fun y => (u x - u y) ^ 2) =
          fun y => (u x - m) ^ 2 - (2 * (u x - m)) * (u y - m) + (u y - m) ^ 2 := by
        ext y; ring
      rw [hexp]
      have h12 : Integrable (fun y => (u x - m) ^ 2 - (2 * (u x - m)) * (u y - m)) (volume.restrict V) :=
        (integrable_const _).sub (hu_sub.const_mul _)
      rw [integral_add h12 hu_sq, integral_sub (integrable_const _) (hu_sub.const_mul _),
        integral_const_mul, hmean0, mul_zero, sub_zero]
      simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, volV]
    simp_rw [hinner]
    rw [integral_add (hu_sq.const_mul volV) (integrable_const _), integral_const_mul]
    simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, volV]
    ring

private lemma variance_approx_bound {d : ℕ} {V : Set (Space d)}
    (hV_fin : volume V < ⊤) {w u : Space d → ℝ}
    (hw : MemLp w 2 (volume.restrict V)) (hu : MemLp u 2 (volume.restrict V)) :
    (∫ x in V, (w x - setAvg V w) ^ 2) ≤
      (∫ x in V, (u x - setAvg V u) ^ 2) +
      2 * Real.sqrt (∫ x in V, (w x - u x) ^ 2) *
        Real.sqrt (∫ x in V, (u x - setAvg V u) ^ 2) +
      ∫ x in V, (w x - u x) ^ 2 := by
  have : IsFiniteMeasure (volume.restrict V) := ⟨by rw [Measure.restrict_apply_univ]; exact hV_fin⟩
  set m := setAvg V u
  have hle_m : (∫ x in V, (w x - setAvg V w) ^ 2) ≤ ∫ x in V, (w x - m) ^ 2 :=
    variance_le_const hV_fin hw m
  have h1 : MemLp (fun x => w x - u x) 2 (volume.restrict V) := hw.sub hu
  have h2 : MemLp (fun x => u x - m) 2 (volume.restrict V) := hu.sub (memLp_const m)
  have hexp : (fun x => (w x - m) ^ 2) =
      fun x => (u x - m) ^ 2 + 2 * ((w x - u x) * (u x - m)) + (w x - u x) ^ 2 := by
    ext x; ring
  have hcross_int : Integrable (fun x => (w x - u x) * (u x - m)) (volume.restrict V) :=
    h1.integrable_mul h2
  have h12_int : Integrable (fun x => (u x - m) ^ 2 + 2 * ((w x - u x) * (u x - m))) (volume.restrict V) :=
    h2.integrable_sq.add (hcross_int.const_mul 2)
  have hsplit : (∫ x in V, (w x - m) ^ 2) =
      (∫ x in V, (u x - m) ^ 2) + 2 * (∫ x in V, (w x - u x) * (u x - m)) +
      (∫ x in V, (w x - u x) ^ 2) := by
    rw [hexp, integral_add h12_int h1.integrable_sq, integral_add h2.integrable_sq (hcross_int.const_mul 2),
      integral_const_mul]
  -- Elementary Cauchy-Schwarz: ∫ f * g ≤ √(∫ f^2) * √(∫ g^2)
  have hcs : (∫ x in V, (w x - u x) * (u x - m)) ≤
      Real.sqrt (∫ x in V, (w x - u x) ^ 2) * Real.sqrt (∫ x in V, (u x - m) ^ 2) := by
    set A := Real.sqrt (∫ x in V, (w x - u x) ^ 2)
    set B := Real.sqrt (∫ x in V, (u x - m) ^ 2)
    have hA_nn : 0 ≤ A := Real.sqrt_nonneg _
    have hB_nn : 0 ≤ B := Real.sqrt_nonneg _
    have hA2 : A ^ 2 = ∫ x in V, (w x - u x) ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have hB2 : B ^ 2 = ∫ x in V, (u x - m) ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A ^ 2 - 2 * t * (∫ x in V, (w x - u x) * (u x - m)) + B ^ 2 := by
      intro t
      have hnn : 0 ≤ ∫ x in V, (t * (w x - u x) - (u x - m)) ^ 2 := integral_nonneg fun _ => sq_nonneg _
      have heq : (fun x => (t * (w x - u x) - (u x - m)) ^ 2) =
          fun x => t ^ 2 * (w x - u x) ^ 2 - (2 * t) * ((w x - u x) * (u x - m)) + (u x - m) ^ 2 := by
        ext x; ring
      rw [heq] at hnn
      have hi12 : Integrable (fun x => t ^ 2 * (w x - u x) ^ 2 - (2 * t) * ((w x - u x) * (u x - m)))
          (volume.restrict V) := (h1.integrable_sq.const_mul _).sub (hcross_int.const_mul _)
      rw [integral_add hi12 h2.integrable_sq, integral_sub (h1.integrable_sq.const_mul _) (hcross_int.const_mul _),
        integral_const_mul, integral_const_mul, ← hA2, ← hB2] at hnn
      linarith
    by_cases hA0 : A = 0
    · have h0 : ∀ t : ℝ, 0 ≤ -2 * t * (∫ x in V, (w x - u x) * (u x - m)) + B ^ 2 := fun t => by
        have := hquad t; rw [hA0] at this; linarith
      have hI0 : (∫ x in V, (w x - u x) * (u x - m)) = 0 := by
        by_contra hne
        have := h0 ((B ^ 2 + 1) / (2 * (∫ x in V, (w x - u x) * (u x - m))))
        have hcalc : -2 * ((B ^ 2 + 1) / (2 * (∫ x in V, (w x - u x) * (u x - m)))) *
            (∫ x in V, (w x - u x) * (u x - m)) = -(B ^ 2 + 1) := by field_simp [hne]
        linarith
      rw [hI0, hA0, zero_mul]
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have h := hquad (B / A)
      have hcalc : (B / A) ^ 2 * A ^ 2 = B ^ 2 := by field_simp [hA0]
      rw [hcalc] at h
      have hmul := mul_le_mul_of_nonneg_left (show 2 * (B / A) * (∫ x in V, (w x - u x) * (u x - m)) ≤ 2 * B ^ 2 by linarith) hA_pos.le
      have h1 : A * (2 * (B / A) * (∫ x in V, (w x - u x) * (u x - m))) =
          2 * B * (∫ x in V, (w x - u x) * (u x - m)) := by field_simp [hA0]
      rw [h1] at hmul
      by_cases hB0 : B = 0
      · have h0 : ∀ t : ℝ, 0 ≤ t ^ 2 * A ^ 2 - 2 * t * (∫ x in V, (w x - u x) * (u x - m)) := fun t => by
          have := hquad t; rw [hB0] at this; linarith
        have hI0 : (∫ x in V, (w x - u x) * (u x - m)) = 0 := by
          by_contra hne
          have := h0 ((∫ x in V, (w x - u x) * (u x - m)) / A ^ 2)
          have hcalc2 : ((∫ x in V, (w x - u x) * (u x - m)) / A ^ 2) ^ 2 * A ^ 2 -
              2 * ((∫ x in V, (w x - u x) * (u x - m)) / A ^ 2) * (∫ x in V, (w x - u x) * (u x - m)) =
              -((∫ x in V, (w x - u x) * (u x - m)) ^ 2 / A ^ 2) := by field_simp [hA0]; ring
          have hpos : 0 < (∫ x in V, (w x - u x) * (u x - m)) ^ 2 / A ^ 2 :=
            div_pos (sq_pos_of_ne_zero hne) (sq_pos_of_pos hA_pos)
          linarith
        rw [hI0, hB0, mul_zero]
      · have hB_pos : 0 < B := lt_of_le_of_ne hB_nn (Ne.symm hB0)
        nlinarith
  linarith [hle_m, hsplit, hcs]

private def boxSet {d : ℕ} (a b : Fin d → ℝ) : Set (Space d) :=
  {x | ∀ j : Fin d, x j ∈ Ioo (a j) (b j)}

private lemma isOpen_boxSet {d : ℕ} (a b : Fin d → ℝ) : IsOpen (boxSet a b) := by
  have heq : boxSet a b = ⋂ j : Fin d, (fun x : Space d => x j) ⁻¹' Ioo (a j) (b j) := by
    ext x; simp [boxSet]
  rw [heq]
  exact isOpen_iInter_of_finite fun j => isOpen_Ioo.preimage (EuclideanSpace.proj j).continuous

private lemma isBounded_boxSet {d : ℕ} (a b : Fin d → ℝ) : Bornology.IsBounded (boxSet a b) := by
  let R : ℝ := ∑ j : Fin d, (|a j| + |b j|) + 1
  refine Metric.isBounded_iff_subset_closedBall (0 : Space d) |>.mpr ⟨R, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h1 : ‖x‖ ≤ ∑ j : Fin d, |x j| := by
    rw [EuclideanSpace.norm_eq]
    have hsum_nn : 0 ≤ ∑ j : Fin d, |x j| := Finset.sum_nonneg fun j _ => abs_nonneg _
    rw [← Real.sqrt_sq hsum_nn]
    apply Real.sqrt_le_sqrt
    have hsq : ∀ (s : Finset (Fin d)) (f : Fin d → ℝ), (∀ j ∈ s, 0 ≤ f j) →
        ∑ j ∈ s, (f j) ^ 2 ≤ (∑ j ∈ s, f j) ^ 2 := by
      intro s f hf
      induction s using Finset.cons_induction with
      | empty => simp
      | cons k s' hk ih =>
        rw [Finset.sum_cons, Finset.sum_cons]
        have hk0 : 0 ≤ f k := hf k (Finset.mem_cons_self _ _)
        have hs0 : 0 ≤ ∑ j ∈ s', f j := Finset.sum_nonneg fun j hj => hf j (Finset.mem_cons_of_mem hj)
        nlinarith [ih fun j hj => hf j (Finset.mem_cons_of_mem hj)]
    have hnorm_sq : ∀ j : Fin d, ‖x j‖ ^ 2 = |x j| ^ 2 := fun j => by rw [Real.norm_eq_abs]
    simp_rw [hnorm_sq]
    exact hsq Finset.univ (fun j => |x j|) fun j _ => abs_nonneg _
  have h2 : ∑ j : Fin d, |x j| ≤ ∑ j : Fin d, (|a j| + |b j|) := by
    refine Finset.sum_le_sum fun j _ => ?_
    obtain ⟨ha, hb⟩ := hx j
    rw [abs_le]; constructor <;> linarith [neg_abs_le (a j), le_abs_self (b j), abs_nonneg (a j), abs_nonneg (b j)]
  linarith

private lemma boxSet_nonempty {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ j, a j < b j) :
    (boxSet a b).Nonempty :=
  ⟨WithLp.toLp 2 (fun j => (a j + b j) / 2), fun j => by
    show (a j + b j) / 2 ∈ Ioo (a j) (b j)
    constructor <;> linarith [hab j]⟩

private def updateCoord {d : ℕ} (x : Space d) (k : Fin d) (t : ℝ) : Space d :=
  WithLp.toLp 2 (Function.update x.ofLp k t)

private lemma updateCoord_eq_add {d : ℕ} (x : Space d) (k : Fin d) (t : ℝ) :
    updateCoord x k t = x + (t - x k) • EuclideanSpace.single k (1 : ℝ) := by
  ext j
  by_cases hjk : j = k
  · subst hjk
    simp [updateCoord]
  · simp [updateCoord, Function.update, hjk]

private lemma hasDerivAt_comp_updateCoord {d : ℕ} {u : Space d → ℝ}
    (x : Space d) (k : Fin d) (t0 : ℝ)
    (hu : HasFDerivAt u (fderiv ℝ u (updateCoord x k t0)) (updateCoord x k t0)) :
    HasDerivAt (fun t : ℝ => u (updateCoord x k t))
      (coordinateDerivative k u (updateCoord x k t0)) t0 := by
  have hline : HasDerivAt (fun t : ℝ => updateCoord x k t) (EuclideanSpace.single k (1 : ℝ)) t0 := by
    have heq : (fun t : ℝ => updateCoord x k t) =
        fun t : ℝ => x + (t - x k) • EuclideanSpace.single k (1 : ℝ) :=
      funext fun t => updateCoord_eq_add x k t
    rw [heq]
    have hsub : HasDerivAt (fun t : ℝ => t - x k) (1 : ℝ) t0 := by
      simpa using (hasDerivAt_id t0).sub_const (x k)
    have hsmul : HasDerivAt (fun t : ℝ => (t - x k) • EuclideanSpace.single k (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single k (1 : ℝ)) t0 :=
      hsub.smul_const (EuclideanSpace.single k (1 : ℝ))
    simpa using (hasDerivAt_const t0 x).fun_add hsmul
  exact hu.comp_hasDerivAt t0 hline

private lemma intervalIntegral_sq_le_Ioo {c d0 x1 x2 : ℝ} (hcd : c < d0)
    (hx1 : x1 ∈ Ioo c d0) (hx2 : x2 ∈ Ioo c d0)
    {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ t in x1..x2, g t) ^ 2 ≤ (d0 - c) * ∫ t in Ioo c d0, (g t) ^ 2 := by
  have hg_int : IntegrableOn (fun t => |g t|) (Ioo c d0) volume :=
    hg.abs.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hg2_int : IntegrableOn (fun t => (g t) ^ 2) (Ioo c d0) volume :=
    (hg.pow 2).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have habs_le : |∫ t in x1..x2, g t| ≤ ∫ t in Ioo c d0, |g t| := by
    rcases le_total x1 x2 with hle | hle
    · rw [intervalIntegral.integral_of_le hle]
      calc
        |∫ t in Ioc x1 x2, g t| ≤ ∫ t in Ioc x1 x2, |g t| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Ioo c d0, |g t| :=
            setIntegral_mono_set hg_int (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (Filter.Eventually.of_forall fun t ht => ⟨lt_of_lt_of_le hx1.1 ht.1.le, lt_of_le_of_lt ht.2 hx2.2⟩)
    · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hle]
      calc
        |∫ t in Ioc x2 x1, g t| ≤ ∫ t in Ioc x2 x1, |g t| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Ioo c d0, |g t| :=
            setIntegral_mono_set hg_int (Filter.Eventually.of_forall fun _ => abs_nonneg _)
              (Filter.Eventually.of_forall fun t ht => ⟨lt_of_lt_of_le hx2.1 ht.1.le, lt_of_le_of_lt ht.2 hx1.2⟩)
  have hI_pos : 0 < d0 - c := sub_pos.mpr hcd
  have hvol : (volume (Ioo c d0)).toReal = d0 - c := by
    rw [Real.volume_Ioo, ENNReal.toReal_ofReal hI_pos.le]
  have : IsFiniteMeasure (volume.restrict (Ioo c d0)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
  set m : ℝ := (∫ t in Ioo c d0, |g t|) / (d0 - c)
  have hnn : 0 ≤ ∫ t in Ioo c d0, (|g t| - m) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hexp : (fun t => (|g t| - m) ^ 2) = fun t => (g t) ^ 2 - (2 * m) * |g t| + m ^ 2 := by
    ext t; rw [sub_sq, sq_abs]; ring
  rw [hexp] at hnn
  have h12 : Integrable (fun t => (g t) ^ 2 - (2 * m) * |g t|) (volume.restrict (Ioo c d0)) :=
    hg2_int.sub (hg_int.const_mul (2 * m))
  rw [integral_add h12 (integrable_const _), integral_sub hg2_int (hg_int.const_mul (2 * m)),
    integral_const_mul] at hnn
  simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, hvol] at hnn
  have hm_eq : (d0 - c) * m = ∫ t in Ioo c d0, |g t| := by
    dsimp only [m]; field_simp [hI_pos.ne']
  have hcs : (∫ t in Ioo c d0, |g t|) ^ 2 ≤ (d0 - c) * ∫ t in Ioo c d0, (g t) ^ 2 := by
    rw [← hm_eq] at hnn ⊢
    nlinarith [hI_pos]
  have hsq_abs : (∫ t in x1..x2, g t) ^ 2 ≤ (∫ t in Ioo c d0, |g t|) ^ 2 := by
    rw [← sq_abs]
    have hg_nn : 0 ≤ ∫ t in Ioo c d0, |g t| := integral_nonneg fun t => abs_nonneg (g t)
    exact sq_le_sq' (by linarith [abs_nonneg (∫ t in x1..x2, g t)]) habs_le
  exact hsq_abs.trans hcs

private lemma box_integral_update_coord {n : ℕ} (k : Fin (n + 1))
    (a b : Fin (n + 1) → ℝ) (hab : ∀ j, a j < b j) (c d0 : ℝ) (_hcd : c < d0)
    (F : Space (n + 1) → ℝ)
    (hF : IntegrableOn F (boxSet (Function.update a k c) (Function.update b k d0)) volume) :
    (∫ p in boxSet a b, ∫ t in Ioo c d0, F (updateCoord p k t)) =
      (b k - a k) * ∫ q in boxSet (Function.update a k c) (Function.update b k d0), F q := by
  let a' : Fin (n + 1) → ℝ := Function.update a k c
  let b' : Fin (n + 1) → ℝ := Function.update b k d0
  let Bpi : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun j => Ioo (a j) (b j)
  let Bpi' : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun j => Ioo (a' j) (b' j)
  let Bsub : Set (Fin n → ℝ) := Set.univ.pi fun i => Ioo (a (k.succAbove i)) (b (k.succAbove i))
  have hB_meas : MeasurableSet Bpi := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hB'_meas : MeasurableSet Bpi' := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  have hBsub_meas : MeasurableSet Bsub := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  -- Step 1: Pass from Space (n + 1) to Fin (n + 1) → ℝ via WithLp.volume_preserving_ofLp
  let eLp := MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)
  have hmp_Lp : MeasurePreserving eLp volume volume :=
    PiLp.volume_preserving_toLp (Fin (n + 1))
  let eSplit := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k
  have hmp_Split : MeasurePreserving eSplit.symm (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k).symm
  let eComp : (ℝ × (Fin n → ℝ)) ≃ᵐ Space (n + 1) := eSplit.symm.trans eLp
  have hcomp_mp : MeasurePreserving eComp (volume.prod volume) volume :=
    hmp_Lp.comp hmp_Split
  have hpre_B : eComp ⁻¹' boxSet a b = Ioo (a k) (b k) ×ˢ Bsub := by
    ext ⟨s, y⟩
    simp only [Set.mem_preimage, eComp, MeasurableEquiv.coe_trans, Function.comp_apply, boxSet,
      Set.mem_ofPred_eq, Set.mem_prod, Bsub, Set.mem_univ_pi]
    constructor
    · intro h
      refine ⟨?_, fun i => ?_⟩
      · have := h k; simpa [eLp, eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply] using this
      · have := h (k.succAbove i)
        simpa [eLp, eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply] using this
    · rintro ⟨hs, hy⟩ j
      refine k.succAboveCases ?_ ?_ j
      · simpa [eLp, eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply] using hs
      · intro i
        simpa [eLp, eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply] using hy i
  have hpre_B' : eComp ⁻¹' boxSet a' b' = Ioo c d0 ×ˢ Bsub := by
    ext ⟨s, y⟩
    simp only [Set.mem_preimage, eComp, MeasurableEquiv.coe_trans, Function.comp_apply, boxSet,
      Set.mem_ofPred_eq, Set.mem_prod, Bsub, Set.mem_univ_pi]
    constructor
    · intro h
      refine ⟨?_, fun i => ?_⟩
      · have := h k
        simpa [a', b', eLp, eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply] using this
      · have := h (k.succAbove i)
        have hne : k.succAbove i ≠ k := Fin.succAbove_ne k i
        simpa [a', b', Function.update, hne, eLp, eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply] using this
    · rintro ⟨hs, hy⟩ j
      refine k.succAboveCases ?_ ?_ j
      · simpa [a', b', eLp, eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply] using hs
      · intro i
        have hne : k.succAbove i ≠ k := Fin.succAbove_ne k i
        simpa [a', b', Function.update, hne, eLp, eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply] using hy i
  have hupd : ∀ (s t : ℝ) (y : Fin n → ℝ),
      updateCoord (eComp (s, y)) k t = eComp (t, y) := by
    intro s t y
    ext j
    refine k.succAboveCases ?_ ?_ j
    · simp [updateCoord, eComp, eLp, eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply]
    · intro i
      have hne : k.succAbove i ≠ k := Fin.succAbove_ne k i
      simp [updateCoord, Function.update, hne, eComp, eLp, eSplit, MeasurableEquiv.piFinSuccAbove_symm_apply]
  -- Rewrite LHS via hcomp_mp
  have hLHS : (∫ p in boxSet a b, ∫ t in Ioo c d0, F (updateCoord p k t)) =
      ∫ q in Ioo (a k) (b k) ×ˢ Bsub, (∫ t in Ioo c d0, F (eComp (t, q.2))) ∂(volume.prod volume) := by
    rw [← hcomp_mp.setIntegral_preimage_emb eComp.measurableEmbedding
      (fun p => ∫ t in Ioo c d0, F (updateCoord p k t)) (boxSet a b), hpre_B]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod hBsub_meas) fun q _ => ?_
    refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
    rw [hupd q.1 t q.2]
  -- Rewrite RHS via hcomp_mp
  have hRHS : (∫ q in boxSet a' b', F q) =
      ∫ q in Ioo c d0 ×ˢ Bsub, F (eComp q) ∂(volume.prod volume) := by
    rw [← hcomp_mp.setIntegral_preimage_emb eComp.measurableEmbedding F (boxSet a' b'), hpre_B']
  have hF_prod : Integrable (fun q : ℝ × (Fin n → ℝ) => F (eComp q))
      ((volume.restrict (Ioo c d0)).prod (volume.restrict Bsub)) := by
    rw [Measure.prod_restrict, ← hpre_B']
    exact (hcomp_mp.integrableOn_comp_preimage eComp.measurableEmbedding).mpr hF
  rw [hLHS, hRHS, ← Measure.prod_restrict, ← Measure.prod_restrict]
  rw [integral_prod _ (by
    have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo (a k) (b k))) :=
      integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    have h2 : Integrable (fun y : Fin n → ℝ => ∫ t in Ioo c d0, F (eComp (t, y)))
        (volume.restrict Bsub) := hF_prod.integral_prod_right
    simpa using h1.mul_prod h2)]
  dsimp only
  rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_pos.mpr (hab k)).le]
  congr 1
  rw [integral_prod_symm _ hF_prod]

private def hybridPt {d : ℕ} (k : ℕ) (x y : Space d) : Space d :=
  WithLp.toLp 2 fun j : Fin d => if (j : ℕ) < k then x j else y j

private def swapTailLinearEquiv {d : ℕ} (k : ℕ) :
    (Space d × Space d) ≃ₗ[ℝ] (Space d × Space d) where
  toFun p := (hybridPt k p.1 p.2, hybridPt k p.2 p.1)
  invFun p := (hybridPt k p.1 p.2, hybridPt k p.2 p.1)
  map_add' p q := by
    apply Prod.ext <;> (ext j; dsimp [hybridPt]; split_ifs <;> rfl)
  map_smul' c p := by
    apply Prod.ext <;> (ext j; dsimp [hybridPt]; split_ifs <;> rfl)
  left_inv p := by
    apply Prod.ext <;> (ext j; dsimp [hybridPt]; split_ifs <;> rfl)
  right_inv p := by
    apply Prod.ext <;> (ext j; dsimp [hybridPt]; split_ifs <;> rfl)

private def hybridPi {d : ℕ} (k : ℕ) (x y : Fin d → ℝ) : Fin d → ℝ :=
  fun j => if (j : ℕ) < k then x j else y j

private def swapTailPi {d : ℕ} (k : ℕ) :
    (Fin d → ℝ) × (Fin d → ℝ) → (Fin d → ℝ) × (Fin d → ℝ) :=
  fun p => (hybridPi k p.1 p.2, hybridPi k p.2 p.1)

private lemma measurePreserving_prodProdProdComm
    {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    (μα : Measure α) (μβ : Measure β) (μγ : Measure γ) (μδ : Measure δ)
    [SFinite μα] [SFinite μβ] [SFinite μγ] [SFinite μδ] :
    MeasurePreserving (fun p : (α × β) × (γ × δ) => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      ((μα.prod μβ).prod (μγ.prod μδ)) ((μα.prod μγ).prod (μβ.prod μδ)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := α) (β := β) (γ := γ × δ))
      ((μα.prod μβ).prod (μγ.prod μδ)) (μα.prod (μβ.prod (μγ.prod μδ))) :=
    measurePreserving_prodAssoc μα μβ (μγ.prod μδ)
  have h2 : MeasurePreserving (fun p : α × (β × (γ × δ)) => (p.1, ((p.2.1, p.2.2.1), p.2.2.2)))
      (μα.prod (μβ.prod (μγ.prod μδ))) (μα.prod ((μβ.prod μγ).prod μδ)) :=
    (MeasurePreserving.id μα).prod (measurePreserving_prodAssoc μβ μγ μδ).symm
  have h3 : MeasurePreserving (fun p : α × ((β × γ) × δ) => (p.1, ((p.2.1.2, p.2.1.1), p.2.2)))
      (μα.prod ((μβ.prod μγ).prod μδ)) (μα.prod ((μγ.prod μβ).prod μδ)) :=
    (MeasurePreserving.id μα).prod (Measure.measurePreserving_swap.prod (MeasurePreserving.id μδ))
  have h4 : MeasurePreserving (fun p : α × ((γ × β) × δ) => (p.1, (p.2.1.1, (p.2.1.2, p.2.2))))
      (μα.prod ((μγ.prod μβ).prod μδ)) (μα.prod (μγ.prod (μβ.prod μδ))) :=
    (MeasurePreserving.id μα).prod (measurePreserving_prodAssoc μγ μβ μδ)
  have h5 : MeasurePreserving (MeasurableEquiv.prodAssoc (α := α) (β := γ) (γ := β × δ)).symm
      (μα.prod (μγ.prod (μβ.prod μδ))) ((μα.prod μγ).prod (μβ.prod μδ)) :=
    (measurePreserving_prodAssoc μα μγ (μβ.prod μδ)).symm
  exact h5.comp (h4.comp (h3.comp (h2.comp h1)))

private lemma swapTailPi_measurePreserving (d k : ℕ) :
    MeasurePreserving (swapTailPi (d := d) k) (volume.prod volume) (volume.prod volume) := by
  induction d with
  | zero =>
    have heq : swapTailPi (d := 0) k = id := by
      funext ⟨x, y⟩
      exact Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    rw [heq]
    exact MeasurePreserving.id _
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    have he : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)
    have h1 : MeasurePreserving (Prod.map e e) (volume.prod volume)
        ((volume.prod volume).prod (volume.prod volume)) := he.prod he
    have h2 := measurePreserving_prodProdProdComm (volume : Measure ℝ)
      (volume : Measure (Fin n → ℝ)) (volume : Measure ℝ) (volume : Measure (Fin n → ℝ))
    let fLast : ℝ × ℝ → ℝ × ℝ := if n < k then id else Prod.swap
    have hfLast : MeasurePreserving fLast (volume.prod volume) (volume.prod volume) := by
      dsimp only [fLast]
      split_ifs
      · exact MeasurePreserving.id _
      · exact Measure.measurePreserving_swap
    have h3 : MeasurePreserving (Prod.map fLast (swapTailPi (d := n) k))
        ((volume.prod volume).prod (volume.prod volume))
        ((volume.prod volume).prod (volume.prod volume)) := hfLast.prod ih
    have h4 := measurePreserving_prodProdProdComm (volume : Measure ℝ)
      (volume : Measure ℝ) (volume : Measure (Fin n → ℝ)) (volume : Measure (Fin n → ℝ))
    have h5 : MeasurePreserving (Prod.map e.symm e.symm)
        ((volume.prod volume).prod (volume.prod volume)) (volume.prod volume) :=
      he.symm.prod he.symm
    have hcomp := h5.comp (h4.comp (h3.comp (h2.comp h1)))
    have hfun : (Prod.map e.symm e.symm ∘
        (fun p : (ℝ × ℝ) × ((Fin n → ℝ) × (Fin n → ℝ)) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) ∘
        Prod.map fLast (swapTailPi (d := n) k) ∘
        (fun p : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) => ((p.1.1, p.2.1), (p.1.2, p.2.2))) ∘
        Prod.map e e) = swapTailPi (d := n + 1) k := by
      funext ⟨x, y⟩
      apply Prod.ext <;>
      · funext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · simp only [Function.comp_apply, Prod.map_apply, swapTailPi, hybridPi, fLast, e,
            MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
            Fin.insertNth_apply_same, Fin.val_last]
          split_ifs <;> rfl
        · have hcast : i.castSucc = (Fin.last n).succAbove i :=
            (congrFun (Fin.succAbove_last (n := n)) i).symm
          rw [hcast]
          simp only [Function.comp_apply, Prod.map_apply, swapTailPi, hybridPi, e,
            MeasurableEquiv.piFinSuccAbove_apply, MeasurableEquiv.piFinSuccAbove_symm_apply,
            Fin.insertNthEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
            Fin.insertNth_apply_succAbove, Fin.removeNth]
          rw [← hcast]
          simp only [Fin.val_castSucc]
    rwa [hfun] at hcomp

private lemma swapTail_measurePreserving {d : ℕ} (k : ℕ) :
    MeasurePreserving (swapTailLinearEquiv (d := d) k) (volume.prod volume) (volume.prod volume) := by
  have hto : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)) volume volume :=
    PiLp.volume_preserving_toLp (Fin d)
  have hof : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm volume volume :=
    hto.symm
  have hcomp := (hto.prod hto).comp ((swapTailPi_measurePreserving d k).comp (hof.prod hof))
  have hfun : (Prod.map (MeasurableEquiv.toLp 2 (Fin d → ℝ)) (MeasurableEquiv.toLp 2 (Fin d → ℝ)) ∘
      swapTailPi (d := d) k ∘
      Prod.map (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm) =
      swapTailLinearEquiv (d := d) k := by
    funext ⟨x, y⟩; rfl
  rwa [hfun] at hcomp

private lemma box_swapTail_integral {d : ℕ} (k : ℕ) (a b : Fin d → ℝ)
    (g : Space d → ℝ) (hg : IntegrableOn g (boxSet a b) volume) :
    (∫ x in boxSet a b, ∫ y in boxSet a b, g (hybridPt k x y)) =
      (volume (boxSet a b)).toReal * ∫ p in boxSet a b, g p := by
  let B := boxSet a b
  have hB_meas : MeasurableSet B := (isOpen_boxSet a b).measurableSet
  have hB_fin : volume B < ⊤ := (isBounded_boxSet a b).measure_lt_top
  let e := swapTailLinearEquiv (d := d) k
  have hmp := swapTail_measurePreserving (d := d) k
  have hpre_BB : e ⁻¹' (B ×ˢ B) = B ×ˢ B := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_prod, B, boxSet, Set.mem_ofPred_eq, e,
      swapTailLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hybridPt]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j => ?_, fun j => ?_⟩
      · by_cases hjk : (j : ℕ) < k
        · simpa [WithLp.ofLp_toLp, hjk] using h1 j
        · simpa [WithLp.ofLp_toLp, hjk] using h2 j
      · by_cases hjk : (j : ℕ) < k
        · simpa [WithLp.ofLp_toLp, hjk] using h2 j
        · simpa [WithLp.ofLp_toLp, hjk] using h1 j
    · rintro ⟨hx, hy⟩
      refine ⟨fun j => ?_, fun j => ?_⟩
      · by_cases hjk : (j : ℕ) < k
        · simpa [WithLp.ofLp_toLp, hjk] using hx j
        · simpa [WithLp.ofLp_toLp, hjk] using hy j
      · by_cases hjk : (j : ℕ) < k
        · simpa [WithLp.ofLp_toLp, hjk] using hy j
        · simpa [WithLp.ofLp_toLp, hjk] using hx j
  have hprod_int_orig : Integrable (fun p : Space d × Space d => g p.1)
      ((volume.restrict B).prod (volume.restrict B)) := by
    have h1 : Integrable (fun _ : Space d => (1 : ℝ)) (volume.restrict B) :=
      integrableOn_const hB_fin.ne
    simpa using hg.mul_prod h1
  have hprod_int_pull : Integrable (fun p : Space d × Space d => g (hybridPt k p.1 p.2))
      ((volume.restrict B).prod (volume.restrict B)) := by
    rw [Measure.prod_restrict]
    have hemb : MeasurableEmbedding e := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    have h1 : IntegrableOn (fun p : Space d × Space d => g p.1) (B ×ˢ B) (volume.prod volume) := by
      rwa [IntegrableOn, ← Measure.prod_restrict]
    have h2 := (hmp.integrableOn_comp_preimage hemb).mpr h1
    rwa [hpre_BB] at h2
  rw [← integral_prod _ hprod_int_pull, Measure.prod_restrict]
  have hemb : MeasurableEmbedding e := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  have hchg : (∫ p in B ×ˢ B, g (e p).1 ∂(volume.prod volume)) =
      ∫ p in B ×ˢ B, g p.1 ∂(volume.prod volume) := by
    conv_lhs => rw [← hpre_BB]
    exact hmp.setIntegral_preimage_emb hemb (fun p : Space d × Space d => g p.1) (B ×ˢ B)
  have heq_f : (fun p : Space d × Space d => g (hybridPt k p.1 p.2)) = fun p => g (e p).1 := rfl
  rw [heq_f, hchg, ← Measure.prod_restrict, integral_prod _ hprod_int_orig]
  simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]
  rw [integral_const_mul]

private lemma fin_sum_sub_nat (m : ℕ) (f : ℕ → ℝ) :
    ∑ k : Fin m, (f ((k : ℕ) + 1) - f k) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    ring

private lemma sq_sum_le_card_mul_sum_sq_fin {m : ℕ} (f : Fin m → ℝ) :
    (∑ k : Fin m, f k) ^ 2 ≤ (m : ℝ) * ∑ k : Fin m, (f k) ^ 2 := by
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∑ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2 =
      2 * (m : ℝ) * (∑ k : Fin m, (f k) ^ 2) - 2 * (∑ k : Fin m, f k) ^ 2 := by
    have h1 : ∀ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2 =
        (m : ℝ) * (f i) ^ 2 - 2 * (f i * ∑ j : Fin m, f j) + ∑ j : Fin m, (f j) ^ 2 := by
      intro i
      have he : ∀ j : Fin m, (f i - f j) ^ 2 = (f i) ^ 2 - (2 * f i) * f j + (f j) ^ 2 := fun j => by ring
      simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  linarith

private lemma box_poincare_smooth {n : ℕ} (a b : Fin (n + 1) → ℝ) (hab : ∀ j, a j < b j)
    {u : Space (n + 1) → ℝ} (hu_diff : ∀ x : Space (n + 1), HasFDerivAt u (fderiv ℝ u x) x)
    (hu_cont : Continuous u) (hdu_cont : ∀ j : Fin (n + 1), Continuous (coordinateDerivative j u)) :
    (∫ x in boxSet a b, (u x - setAvg (boxSet a b) u) ^ 2) ≤
      (((n + 1 : ℕ) : ℝ) / 2) * ∑ k : Fin (n + 1), (b k - a k) ^ 2 *
        ∫ q in boxSet a b, (coordinateDerivative k u q) ^ 2 := by
  let B := boxSet a b
  have hB_open : IsOpen B := isOpen_boxSet a b
  have hB_bdd : Bornology.IsBounded B := isBounded_boxSet a b
  have hB_fin : volume B < ⊤ := hB_bdd.measure_lt_top
  have : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin⟩
  have hB_ne : B.Nonempty := boxSet_nonempty hab
  have hvol_pos : 0 < (volume B).toReal :=
    ENNReal.toReal_pos (hB_open.measure_pos volume hB_ne).ne' hB_fin.ne
  have hcomp_B : IsCompact (closure B) := Metric.isCompact_of_isClosed_isBounded isClosed_closure hB_bdd.closure
  have hu_memLp : MemLp u 2 (volume.restrict B) := by
    obtain ⟨M, hM⟩ := hcomp_B.exists_bound_of_continuousOn hu_cont.continuousOn
    exact MemLp.of_bound hu_cont.aestronglyMeasurable M
      ((ae_restrict_iff' hB_open.measurableSet).mpr (Filter.Eventually.of_forall fun x hx =>
        hM x (subset_closure hx)))
  have hdu_int : ∀ k : Fin (n + 1), IntegrableOn (fun q => (coordinateDerivative k u q) ^ 2) B volume := by
    intro k
    exact ((hdu_cont k).pow 2).continuousOn.integrableOn_compact hcomp_B |>.mono_set subset_closure
  -- Pointwise bound on (u x - u y)^2 for x, y ∈ B
  have hpt : ∀ x ∈ B, ∀ y ∈ B, (u x - u y) ^ 2 ≤
      ((n + 1 : ℕ) : ℝ) * ∑ k : Fin (n + 1), (b k - a k) *
        ∫ t in Ioo (a k) (b k), (coordinateDerivative k u (updateCoord (hybridPt k x y) k t)) ^ 2 := by
    intro x hx y hy
    have htele : u x - u y = ∑ k : Fin (n + 1), (u (hybridPt ((k : ℕ) + 1) x y) - u (hybridPt k x y)) := by
      have h0 : hybridPt 0 x y = y := by ext j; change (if (j : ℕ) < 0 then x j else y j) = y j; simp
      have hd : hybridPt (n + 1) x y = x := by ext j; change (if (j : ℕ) < n + 1 then x j else y j) = x j; simp [j.isLt]
      conv_lhs => rw [← hd, ← h0]
      exact (fin_sum_sub_nat (n + 1) (fun k : ℕ => u (hybridPt k x y))).symm
    have hcs_fin : (∑ k : Fin (n + 1), (u (hybridPt ((k : ℕ) + 1) x y) - u (hybridPt k x y))) ^ 2 ≤
        ((n + 1 : ℕ) : ℝ) * ∑ k : Fin (n + 1), (u (hybridPt ((k : ℕ) + 1) x y) - u (hybridPt k x y)) ^ 2 :=
      sq_sum_le_card_mul_sum_sq_fin fun k : Fin (n + 1) => u (hybridPt ((k : ℕ) + 1) x y) - u (hybridPt k x y)
    rw [htele]
    refine hcs_fin.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _))
    -- 1D FTC along coordinate k from y k to x k
    have hp0 : updateCoord (hybridPt k x y) k (y k) = hybridPt k x y := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [updateCoord, hybridPt]
      · simp [updateCoord, Function.update, hjk, hybridPt]
    have hp1 : updateCoord (hybridPt k x y) k (x k) = hybridPt ((k : ℕ) + 1) x y := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [updateCoord, hybridPt]
      · simp only [updateCoord, Function.update, hjk, dif_neg, not_false_eq_true, hybridPt]
        have hiff : (j : ℕ) < (k : ℕ) + 1 ↔ (j : ℕ) < (k : ℕ) := by
          constructor
          · intro hlt; exact lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) fun heq => hjk (Fin.ext heq)
          · intro hlt; exact Nat.lt_succ_of_lt hlt
        simp [hiff]
    have hftc : (∫ t in (y k)..(x k), coordinateDerivative k u (updateCoord (hybridPt k x y) k t)) =
        u (hybridPt ((k : ℕ) + 1) x y) - u (hybridPt k x y) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (a := y k) (b := x k)
        (f := fun t : ℝ => u (updateCoord (hybridPt k x y) k t))
        (f' := fun t : ℝ => coordinateDerivative k u (updateCoord (hybridPt k x y) k t))
        (fun t _ => hasDerivAt_comp_updateCoord (hybridPt k x y) k t (hu_diff _))
        (by
          have hcont_line : Continuous (fun t : ℝ => updateCoord (hybridPt k x y) k t) := by
            have heq : (fun t : ℝ => updateCoord (hybridPt k x y) k t) =
                fun t : ℝ => hybridPt k x y + (t - (hybridPt k x y) k) • EuclideanSpace.single k (1 : ℝ) :=
              funext fun t => updateCoord_eq_add _ _ _
            rw [heq]
            exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
          exact ((hdu_cont k).comp hcont_line).intervalIntegrable _ _)
      rwa [hp0, hp1] at h
    rw [← hftc]
    have hcont_g : Continuous (fun t : ℝ => coordinateDerivative k u (updateCoord (hybridPt k x y) k t)) := by
      have hline_c : Continuous (fun t : ℝ => updateCoord (hybridPt k x y) k t) := by
        have heq : (fun t : ℝ => updateCoord (hybridPt k x y) k t) =
            fun t : ℝ => hybridPt k x y + (t - (hybridPt k x y) k) • EuclideanSpace.single k (1 : ℝ) :=
          funext fun t => updateCoord_eq_add _ _ _
        rw [heq]
        exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
      exact (hdu_cont k).comp hline_c
    exact intervalIntegral_sq_le_Ioo (hab k) (hy k) (hx k) hcont_g
  -- Integrate pointwise bound over B × B
  have hRHS_each_int : ∀ k : Fin (n + 1),
      IntegrableOn (fun p : Space (n + 1) =>
        ∫ t in Ioo (a k) (b k), (coordinateDerivative k u (updateCoord p k t)) ^ 2) B volume := by
    intro k
    have hupd_cont : Continuous (fun q : Space (n + 1) × ℝ => updateCoord q.1 k q.2) := by
      have heq : (fun q : Space (n + 1) × ℝ => updateCoord q.1 k q.2) =
          fun q => q.1 + (q.2 - q.1 k) • EuclideanSpace.single k (1 : ℝ) :=
        funext fun q => updateCoord_eq_add q.1 k q.2
      rw [heq]
      exact continuous_fst.add
        ((continuous_snd.sub ((EuclideanSpace.proj k).continuous.comp continuous_fst)).smul continuous_const)
    have hcont_prod : Continuous (fun q : Space (n + 1) × ℝ =>
        (coordinateDerivative k u (updateCoord q.1 k q.2)) ^ 2) :=
      ((hdu_cont k).comp hupd_cont).pow 2
    have hprod_int : Integrable (fun q : Space (n + 1) × ℝ =>
        (coordinateDerivative k u (updateCoord q.1 k q.2)) ^ 2)
        ((volume.restrict B).prod (volume.restrict (Ioo (a k) (b k)))) := by
      rw [Measure.prod_restrict]
      exact (hcont_prod.continuousOn.integrableOn_compact (hcomp_B.prod isCompact_Icc)).mono_set
        (Set.prod_mono subset_closure Ioo_subset_Icc_self)
    exact hprod_int.integral_prod_left
  have hRHS_xy_int : ∀ (k : Fin (n + 1)) (x : Space (n + 1)),
      IntegrableOn (fun y : Space (n + 1) =>
        ∫ t in Ioo (a k) (b k), (coordinateDerivative k u (updateCoord (hybridPt k x y) k t)) ^ 2) B volume := by
    intro k x
    have hhyb_cont : Continuous (fun q : Space (n + 1) × ℝ => updateCoord (hybridPt k x q.1) k q.2) := by
      have hhyb : Continuous (fun y : Space (n + 1) => hybridPt k x y) := by
        have heq : (fun y : Space (n + 1) => hybridPt k x y) =
            fun y => (swapTailLinearEquiv k (x, y)).1 := rfl
        rw [heq]
        exact continuous_fst.comp ((swapTailLinearEquiv k).toContinuousLinearEquiv.continuous.comp
          (continuous_const.prodMk continuous_id))
      have heq2 : (fun q : Space (n + 1) × ℝ => updateCoord (hybridPt k x q.1) k q.2) =
          fun q => hybridPt k x q.1 + (q.2 - (hybridPt k x q.1) k) • EuclideanSpace.single k (1 : ℝ) :=
        funext fun q => updateCoord_eq_add _ _ _
      rw [heq2]
      exact (hhyb.comp continuous_fst).add
        ((continuous_snd.sub ((EuclideanSpace.proj k).continuous.comp (hhyb.comp continuous_fst))).smul continuous_const)
    have hcont_prod : Continuous (fun q : Space (n + 1) × ℝ =>
        (coordinateDerivative k u (updateCoord (hybridPt k x q.1) k q.2)) ^ 2) :=
      ((hdu_cont k).comp hhyb_cont).pow 2
    have hprod_int : Integrable (fun q : Space (n + 1) × ℝ =>
        (coordinateDerivative k u (updateCoord (hybridPt k x q.1) k q.2)) ^ 2)
        ((volume.restrict B).prod (volume.restrict (Ioo (a k) (b k)))) := by
      rw [Measure.prod_restrict]
      exact (hcont_prod.continuousOn.integrableOn_compact (hcomp_B.prod isCompact_Icc)).mono_set
        (Set.prod_mono subset_closure Ioo_subset_Icc_self)
    exact hprod_int.integral_prod_left
  have hRHS_x_int : ∀ k : Fin (n + 1),
      IntegrableOn (fun x : Space (n + 1) =>
        ∫ y in B, ∫ t in Ioo (a k) (b k),
          (coordinateDerivative k u (updateCoord (hybridPt k x y) k t)) ^ 2) B volume := by
    intro k
    have hmp := swapTail_measurePreserving (d := n + 1) k
    let e := swapTailLinearEquiv (d := n + 1) k
    have hemb : MeasurableEmbedding e := e.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
    have hpre_BB : e ⁻¹' (B ×ˢ B) = B ×ˢ B := by
      ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_prod, B, boxSet, Set.mem_ofPred_eq, e,
        swapTailLinearEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, hybridPt]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨fun j => ?_, fun j => ?_⟩
        · by_cases hjk : (j : ℕ) < (k : ℕ)
          · simpa [WithLp.ofLp_toLp, hjk] using h1 j
          · simpa [WithLp.ofLp_toLp, hjk] using h2 j
        · by_cases hjk : (j : ℕ) < (k : ℕ)
          · simpa [WithLp.ofLp_toLp, hjk] using h2 j
          · simpa [WithLp.ofLp_toLp, hjk] using h1 j
      · rintro ⟨hx, hy⟩
        refine ⟨fun j => ?_, fun j => ?_⟩
        · by_cases hjk : (j : ℕ) < (k : ℕ)
          · simpa [WithLp.ofLp_toLp, hjk] using hx j
          · simpa [WithLp.ofLp_toLp, hjk] using hy j
        · by_cases hjk : (j : ℕ) < (k : ℕ)
          · simpa [WithLp.ofLp_toLp, hjk] using hy j
          · simpa [WithLp.ofLp_toLp, hjk] using hx j
    have h1 : IntegrableOn (fun p : Space (n + 1) × Space (n + 1) =>
        ∫ t in Ioo (a k) (b k), (coordinateDerivative k u (updateCoord p.1 k t)) ^ 2)
        (B ×ˢ B) (volume.prod volume) := by
      rw [IntegrableOn, ← Measure.prod_restrict]
      have hc : Integrable (fun _ : Space (n + 1) => (1 : ℝ)) (volume.restrict B) :=
        integrableOn_const hB_fin.ne
      simpa using (hRHS_each_int k).mul_prod hc
    have h2 : Integrable (fun p : Space (n + 1) × Space (n + 1) =>
        ∫ t in Ioo (a k) (b k), (coordinateDerivative k u (updateCoord (hybridPt k p.1 p.2) k t)) ^ 2)
        ((volume.restrict B).prod (volume.restrict B)) := by
      rw [Measure.prod_restrict]
      have hpull := (hmp.integrableOn_comp_preimage hemb).mpr h1
      rwa [hpre_BB] at hpull
    exact h2.integral_prod_left
  have hLHS_y_int : ∀ x : Space (n + 1), IntegrableOn (fun y => (u x - u y) ^ 2) B volume := fun x =>
    ((memLp_const (u x)).sub hu_memLp).integrable_sq
  have hLHS_x_int : IntegrableOn (fun x => ∫ y in B, (u x - u y) ^ 2) B volume := by
    have hcont_prod : Continuous (fun p : Space (n + 1) × Space (n + 1) => (u p.1 - u p.2) ^ 2) :=
      ((hu_cont.comp continuous_fst).sub (hu_cont.comp continuous_snd)).pow 2
    have hprod_int : Integrable (fun p : Space (n + 1) × Space (n + 1) => (u p.1 - u p.2) ^ 2)
        ((volume.restrict B).prod (volume.restrict B)) := by
      rw [Measure.prod_restrict]
      exact (hcont_prod.continuousOn.integrableOn_compact (hcomp_B.prod hcomp_B)).mono_set
        (Set.prod_mono subset_closure subset_closure)
    exact hprod_int.integral_prod_left
  have hdouble : (∫ x in B, ∫ y in B, (u x - u y) ^ 2) ≤
      ((n + 1 : ℕ) : ℝ) * (volume B).toReal * ∑ k : Fin (n + 1), (b k - a k) ^ 2 *
        ∫ q in B, (coordinateDerivative k u q) ^ 2 := by
    have hinner_le : ∀ x ∈ B, (∫ y in B, (u x - u y) ^ 2) ≤
        ((n + 1 : ℕ) : ℝ) * ∑ k : Fin (n + 1), (b k - a k) *
          ∫ y in B, ∫ t in Ioo (a k) (b k),
            (coordinateDerivative k u (updateCoord (hybridPt k x y) k t)) ^ 2 := by
      intro x hx
      have hmono := setIntegral_mono_on (hLHS_y_int x)
        ((integrable_finsetSum _ fun k _ => (hRHS_xy_int k x).const_mul (b k - a k)).const_mul ((n + 1 : ℕ) : ℝ))
        hB_open.measurableSet (fun y hy => hpt x hx y hy)
      rw [integral_const_mul, integral_finsetSum _ fun k _ => (hRHS_xy_int k x).const_mul (b k - a k)] at hmono
      simp_rw [integral_const_mul] at hmono
      exact hmono
    have houter_le := setIntegral_mono_on hLHS_x_int
      ((integrable_finsetSum _ fun k _ => (hRHS_x_int k).const_mul (b k - a k)).const_mul ((n + 1 : ℕ) : ℝ))
      hB_open.measurableSet hinner_le
    rw [integral_const_mul, integral_finsetSum _ fun k _ => (hRHS_x_int k).const_mul (b k - a k)] at houter_le
    have hstep : ∑ k : Fin (n + 1), ∫ x in B, (b k - a k) *
          (∫ y in B, ∫ t in Ioo (a k) (b k),
            (coordinateDerivative k u (updateCoord (hybridPt k x y) k t)) ^ 2) =
        (volume B).toReal * ∑ k : Fin (n + 1), (b k - a k) ^ 2 *
          ∫ q in B, (coordinateDerivative k u q) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_const_mul, box_swapTail_integral k a b _ (hRHS_each_int k)]
      have hFub := box_integral_update_coord k a b hab (a k) (b k) (hab k)
        (fun q => (coordinateDerivative k u q) ^ 2)
        (by simpa [Function.update_eq_self] using hdu_int k)
      simp only [Function.update_eq_self] at hFub
      rw [hFub]
      ring
    rw [hstep] at houter_le
    linarith
  have hvar := variance_eq_half_double_integral hB_fin hu_memLp
  have h2vol : 0 < 2 * (volume B).toReal := by positivity
  have hle : 2 * (volume B).toReal * (∫ x in B, (u x - setAvg B u) ^ 2) ≤
      2 * (volume B).toReal * ((((n + 1 : ℕ) : ℝ) / 2) * ∑ k : Fin (n + 1), (b k - a k) ^ 2 *
        ∫ q in B, (coordinateDerivative k u q) ^ 2) := by
    rw [hvar]; linarith
  exact le_of_mul_le_mul_left hle h2vol

private lemma box_poincare {d : ℕ} {Ω : Set (Space d)} (hopen : IsOpen Ω)
    (hbdd : Bornology.IsBounded Ω) (a b : Fin d → ℝ) (hab : ∀ j, a j < b j)
    (hclosure : closure (boxSet a b) ⊆ Ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Space d → ℝ) (Dw : Space d → Fin d → ℝ),
      MemLp w 2 (volume.restrict Ω) →
      (∀ j : Fin d, MemLp (fun x => Dw x j) 2 (volume.restrict Ω) ∧ IsWeakPartial Ω j w (fun x => Dw x j)) →
      (∫ x in boxSet a b, (w x - setAvg (boxSet a b) w) ^ 2) ≤
        C * ∫ x in Ω, ∑ j : Fin d, (Dw x j) ^ 2 := by
  cases d with
  | zero =>
    refine ⟨0, le_rfl, fun w Dw hw _ => ?_⟩
    have hB_fin : volume (boxSet a b) < ⊤ := (isBounded_boxSet a b).measure_lt_top
    have hwB : MemLp w 2 (volume.restrict (boxSet a b)) :=
      hw.mono_measure (Measure.restrict_mono (subset_closure.trans hclosure) le_rfl)
    have h0 : (∫ x in boxSet a b, (w x - w 0) ^ 2) = 0 := by
      have heq : ∀ x : Space 0, (w x - w 0) ^ 2 = 0 := fun x => by
        have hx : x = 0 := Subsingleton.elim x 0
        rw [hx, sub_self, zero_pow two_ne_zero]
      simp [heq]
    have hle := variance_le_const hB_fin hwB (w 0)
    rw [h0] at hle
    simpa using hle
  | succ n =>
    let B := boxSet a b
    have hB_open : IsOpen B := isOpen_boxSet a b
    have hB_bdd : Bornology.IsBounded B := isBounded_boxSet a b
    have hB_fin : volume B < ⊤ := hB_bdd.measure_lt_top
    have hB_sub : B ⊆ Ω := subset_closure.trans hclosure
    have hcomp_B : IsCompact (closure B) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hB_bdd.closure
    -- Distance from compact closure B to closed Ωᶜ is positive
    have hr0_ex : ∃ r0 : ℝ, 0 < r0 ∧ ∀ x ∈ B, Metric.closedBall x r0 ⊆ Ω := by
      have hdisj : Disjoint (closure B) Ωᶜ := Set.disjoint_compl_right_iff_subset.mpr hclosure
      by_cases hcompl : Ωᶜ.Nonempty
      · have hcont : Continuous (fun x : Space (n + 1) => Metric.infDist x Ωᶜ) :=
          Metric.continuous_infDist_pt Ωᶜ
        have hne : (closure B).Nonempty := (boxSet_nonempty hab).closure
        obtain ⟨x0, hx0_mem, hx0_min⟩ := hcomp_B.exists_isMinOn hne hcont.continuousOn
        have hpos : 0 < Metric.infDist x0 Ωᶜ := by
          rw [← hopen.isClosed_compl.notMem_iff_infDist_pos hcompl]
          exact fun hmem => hmem (hclosure hx0_mem)
        refine ⟨Metric.infDist x0 Ωᶜ / 2, by positivity, fun x hx y hy => ?_⟩
        by_contra hy_not
        have h1 : Metric.infDist x0 Ωᶜ ≤ Metric.infDist x Ωᶜ := hx0_min (subset_closure hx)
        have h2 : Metric.infDist x Ωᶜ ≤ dist x y := Metric.infDist_le_dist_of_mem hy_not
        rw [Metric.mem_closedBall, dist_comm] at hy
        linarith
      · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hcompl
        exact ⟨1, one_pos, fun x _ => by rw [hcompl]; exact Set.subset_univ _⟩
    obtain ⟨r0, hr0_pos, hr0_sub⟩ := hr0_ex
    set M_width : ℝ := ∑ k : Fin (n + 1), (b k - a k) ^ 2
    set C : ℝ := (((n + 1 : ℕ) : ℝ) / 2) * M_width
    have hC_nn : 0 ≤ C := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    refine ⟨C, hC_nn, fun w Dw hw hDw => ?_⟩
    have hwB : MemLp w 2 (volume.restrict B) := hw.mono_measure (Measure.restrict_mono hB_sub le_rfl)
    set E : ℝ := ∫ x in Ω, ∑ j : Fin (n + 1), (Dw x j) ^ 2
    have hE_nn : 0 ≤ E := integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hE_eq : E = ∑ j : Fin (n + 1), ∫ x in Ω, (Dw x j) ^ 2 :=
      integral_finsetSum _ fun j _ => (hDw j).1.integrable_sq
    refine le_of_forall_pos_le_add fun ε hε => ?_
    -- Choose η > 0 small enough that 2√η √(C E) + η ≤ ε
    set S_bound : ℝ := Real.sqrt (C * E)
    set η : ℝ := min (ε / 2) ((ε / (4 * (S_bound + 1))) ^ 2)
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    -- Apply L2 translation continuity to Ω.indicator w
    have htend := tendsto_l2_translate ((memLp_indicator_iff_restrict hopen.measurableSet).mpr hw)
    rw [Metric.tendsto_nhds] at htend
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (htend η hη_pos)
    set r : ℝ := min r0 (δ / 2)
    have hr_pos : 0 < r := lt_min hr0_pos (by positivity)
    let u : Space (n + 1) → ℝ := shiftedMoll Ω 0 r hr_pos w
    have hu_diff : ∀ x : Space (n + 1), HasFDerivAt u (fderiv ℝ u x) x := fun x =>
      (shiftedMoll_hasFDerivAt hbdd 0 r hr_pos hw x).differentiableAt.hasFDerivAt
    have hu_cont : Continuous u :=
      continuous_iff_continuousAt.mpr fun x => (hu_diff x).continuousAt
    have hdu_cont : ∀ j : Fin (n + 1), Continuous (coordinateDerivative j u) :=
      fun j => shiftedMoll_coordDeriv_continuous hbdd 0 r hr_pos hw j
    have hdu_eq_B : ∀ (j : Fin (n + 1)) (x : Space (n + 1)), x ∈ B →
        coordinateDerivative j u x = shiftedMoll Ω 0 r hr_pos (fun y => Dw y j) x := by
      intro j x hx
      refine shiftedMoll_coordDeriv_eq hopen hbdd 0 r hr_pos hw (hDw j).2 ?_
      rw [add_zero]
      exact (Metric.closedBall_subset_closedBall (min_le_left _ _)).trans (hr0_sub x hx)
    have hu_poinc : (∫ x in B, (u x - setAvg B u) ^ 2) ≤ C * E := by
      have hsm := box_poincare_smooth a b hab hu_diff hu_cont hdu_cont
      have hterm : ∀ k : Fin (n + 1),
          (∫ q in B, (coordinateDerivative k u q) ^ 2) ≤ ∫ y in Ω, (Dw y k) ^ 2 := by
        intro k
        have heq : (∫ q in B, (coordinateDerivative k u q) ^ 2) =
            ∫ q in B, (shiftedMoll Ω 0 r hr_pos (fun y => Dw y k) q) ^ 2 :=
          setIntegral_congr_fun hB_open.measurableSet fun q hq => by rw [hdu_eq_B k q hq]
        rw [heq]
        exact shiftedMoll_l2_le hopen hbdd 0 r hr_pos (hDw k).1
      have hsum_le : ∑ k : Fin (n + 1), (b k - a k) ^ 2 * ∫ q in B, (coordinateDerivative k u q) ^ 2 ≤
          M_width * E := by
        rw [hE_eq]
        calc
          ∑ k : Fin (n + 1), (b k - a k) ^ 2 * ∫ q in B, (coordinateDerivative k u q) ^ 2
              ≤ ∑ k : Fin (n + 1), (b k - a k) ^ 2 * ∫ y in Ω, (Dw y k) ^ 2 :=
                Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hterm k) (sq_nonneg _)
          _ ≤ ∑ k : Fin (n + 1), (b k - a k) ^ 2 * ∑ j : Fin (n + 1), ∫ y in Ω, (Dw y j) ^ 2 :=
                Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
                  (Finset.single_le_sum (f := fun j => ∫ y in Ω, (Dw y j) ^ 2)
                    (fun j _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ k))
                  (sq_nonneg _)
          _ = M_width * ∑ j : Fin (n + 1), ∫ y in Ω, (Dw y j) ^ 2 := by
                rw [← Finset.sum_mul]
      calc
        (∫ x in B, (u x - setAvg B u) ^ 2)
            ≤ (((n + 1 : ℕ) : ℝ) / 2) * ∑ k : Fin (n + 1), (b k - a k) ^ 2 *
              ∫ q in B, (coordinateDerivative k u q) ^ 2 := hsm
        _ ≤ (((n + 1 : ℕ) : ℝ) / 2) * (M_width * E) :=
              mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = C * E := by ring
    have hdiff_le : (∫ x in B, (w x - u x) ^ 2) ≤ η := by
      have hsym : (∫ x in B, (w x - u x) ^ 2) = ∫ x in B, (u x - w x) ^ 2 :=
        integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
      rw [hsym]
      refine shiftedMoll_l2_sub_le hopen hbdd hB_sub hB_open.measurableSet 0 r hr_pos hw fun z hz => ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      have hz_lt : dist z 0 < δ := by
        rw [dist_zero_right]
        linarith [min_le_right r0 (δ / 2)]
      have hlt := hδ hz_lt
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hlt
      exact hlt.le
    have hu_memLp : MemLp u 2 (volume.restrict B) := by
      obtain ⟨M, hM⟩ := hcomp_B.exists_bound_of_continuousOn hu_cont.continuousOn
      have : IsFiniteMeasure (volume.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact hB_fin⟩
      exact MemLp.of_bound hu_cont.aestronglyMeasurable M
        ((ae_restrict_iff' hB_open.measurableSet).mpr (Filter.Eventually.of_forall fun x hx =>
          hM x (subset_closure hx)))
    have hvar := variance_approx_bound hB_fin hwB hu_memLp
    have hsq1 : Real.sqrt (∫ x in B, (w x - u x) ^ 2) ≤ Real.sqrt η := Real.sqrt_le_sqrt hdiff_le
    have hsq2 : Real.sqrt (∫ x in B, (u x - setAvg B u) ^ 2) ≤ S_bound := Real.sqrt_le_sqrt hu_poinc
    have hη1 : η ≤ ε / 2 := min_le_left _ _
    have hη2 : Real.sqrt η ≤ ε / (4 * (S_bound + 1)) := by
      have h := Real.sqrt_le_sqrt (min_le_right (ε / 2) ((ε / (4 * (S_bound + 1))) ^ 2))
      rwa [Real.sqrt_sq (by positivity)] at h
    have hcross : 2 * Real.sqrt (∫ x in B, (w x - u x) ^ 2) *
        Real.sqrt (∫ x in B, (u x - setAvg B u) ^ 2) ≤ ε / 2 := by
      calc
        2 * Real.sqrt (∫ x in B, (w x - u x) ^ 2) *
            Real.sqrt (∫ x in B, (u x - setAvg B u) ^ 2)
            ≤ 2 * Real.sqrt η * S_bound := by
              have := mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
              linarith
        _ ≤ 2 * (ε / (4 * (S_bound + 1))) * S_bound := by
              have := mul_le_mul_of_nonneg_right hη2 (Real.sqrt_nonneg (C * E))
              linarith
        _ ≤ ε / 2 := by
              have hSnn : 0 ≤ S_bound := Real.sqrt_nonneg _
              have hpos : 0 < 4 * (S_bound + 1) := by positivity
              rw [show 2 * (ε / (4 * (S_bound + 1))) * S_bound = (2 * S_bound * ε) / (4 * (S_bound + 1)) by ring,
                div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
              nlinarith
    linarith [hvar, hu_poinc, hdiff_le, hη1, hcross]

-- Section P5: Boundary subgraph Poincare (zero diffeomorphisms, inward-shifted bump + vertical FTC)

private lemma euclid_eq_sum_single {d : ℕ} (v : Space d) :
    v = ∑ j : Fin d, (v j) • EuclideanSpace.single j (1 : ℝ) := by
  ext i
  rw [WithLp.ofLp_sum, Finset.sum_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

private lemma mvt_c1_segment {d : ℕ} {ρ : Space d → ℝ} (hρ : ContDiff ℝ 1 ρ)
    (p q : Space d) :
    ∃ t ∈ Ioo (0 : ℝ) 1,
      ρ q - ρ p = ∑ j : Fin d, (q j - p j) * coordinateDerivative j ρ (p + t • (q - p)) := by
  let γ : ℝ → Space d := fun t => p + t • (q - p)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (q - p) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => s • (q - p)) ((1 : ℝ) • (q - p)) t :=
      (hasDerivAt_id t).smul_const (q - p)
    simpa [γ] using (hasDerivAt_const t p).fun_add h1
  have hcomp_deriv : ∀ t : ℝ,
      HasDerivAt (fun s => ρ (γ s)) (fderiv ℝ ρ (γ t) (q - p)) t := fun t =>
    (hρ.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
  have hcont : ContinuousOn (fun s => ρ (γ s)) (Icc (0 : ℝ) 1) :=
    (hρ.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
  have hmvt_ex : ∃ t ∈ Ioo (0 : ℝ) 1, deriv (fun s => ρ (γ s)) t = (ρ (γ 1) - ρ (γ 0)) / (1 - 0) :=
    exists_deriv_eq_slope (fun s => ρ (γ s)) (by norm_num : (0 : ℝ) < 1)
      hcont (fun s _ => (hcomp_deriv s).differentiableAt.differentiableWithinAt)
  obtain ⟨t, ht, hslope⟩ := hmvt_ex
  rw [(hcomp_deriv t).deriv] at hslope
  refine ⟨t, ht, ?_⟩
  have hγ0 : γ 0 = p := by simp [γ]
  have hγ1 : γ 1 = q := by simp [γ]
  rw [hγ1, hγ0, sub_zero, div_one] at hslope
  rw [← hslope]
  have hbasis : q - p = ∑ j : Fin d, (q j - p j) • EuclideanSpace.single j (1 : ℝ) :=
    euclid_eq_sum_single (q - p)
  conv_lhs => rw [hbasis]
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => by
    rw [map_smul, smul_eq_mul]; rfl

private lemma boundary_box_setup {n : ℕ} {Ω : Set (Space (n + 1))}
    (hΩ : IsC31Domain Ω) {x0 : Space (n + 1)} (hx0 : x0 ∈ frontier Ω) :
    ∃ (ρ : Space (n + 1) → ℝ) (k0 : Fin (n + 1))
      (s c M R r1 a_vert b_vert a_bot b_bot : ℝ),
      ContDiff ℝ 1 ρ ∧ Ω = {x | ρ x < 0} ∧
      (s = 1 ∨ s = -1) ∧ s ^ 2 = 1 ∧ |s| = 1 ∧
      0 < c ∧ 0 < M ∧ 0 < R ∧ 0 < r1 ∧ r1 ≤ R / 2 ∧
      (∀ y : Space (n + 1), (∀ j : Fin (n + 1), |y j - x0 j| ≤ 2 * R) →
        c ≤ s * coordinateDerivative k0 ρ y ∧ ∀ j : Fin (n + 1), |coordinateDerivative j ρ y| ≤ M) ∧
      a_vert < b_vert ∧ b_vert - a_vert = 3 * R / 2 ∧
      a_bot < b_bot ∧ b_bot - a_bot = R / 2 ∧
      (∀ t : ℝ, t ∈ Ioo a_vert b_vert ↔ -R < s * (t - x0 k0) ∧ s * (t - x0 k0) < R / 2) ∧
      (∀ t : ℝ, t ∈ Ioo a_bot b_bot ↔ -R < s * (t - x0 k0) ∧ s * (t - x0 k0) < -(R / 2)) ∧
      Ioo a_bot b_bot ⊆ Ioo a_vert b_vert ∧
      boxSet (Function.update (Function.update (fun j => x0 j - r1) k0 a_vert) k0 a_bot)
             (Function.update (Function.update (fun j => x0 j + r1) k0 b_vert) k0 b_bot) ⊆ Ω := by
  obtain ⟨_hopen, _hconn, _hbdd, ρ, hρ3, hΩ_eq, hfr⟩ := hΩ
  have hρ1 : ContDiff ℝ 1 ρ := hρ3.of_le (by norm_num)
  obtain ⟨hρx0, hdfx0, _⟩ := hfr x0 hx0
  -- Step 1: Pick coordinate k0 with nonvanishing partial derivative at x0
  have hk0_ex : ∃ k0 : Fin (n + 1), coordinateDerivative k0 ρ x0 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hdfx0
    ext v
    have hv : v = ∑ j : Fin (n + 1), (v j) • EuclideanSpace.single j (1 : ℝ) :=
      euclid_eq_sum_single v
    rw [hv, map_sum]
    simp only [map_smul, smul_eq_mul]
    have h0 : ∀ j : Fin (n + 1), v j * fderiv ℝ ρ x0 (EuclideanSpace.single j (1 : ℝ)) = 0 := fun j => by
      have := hall j; unfold coordinateDerivative at this; rw [this, mul_zero]
    simp [h0]
  obtain ⟨k0, hk0⟩ := hk0_ex
  have hs_ex : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ s ^ 2 = 1 ∧ |s| = 1 ∧ 0 < s * coordinateDerivative k0 ρ x0 := by
    rcases lt_or_gt_of_ne hk0 with hlt | hgt
    · exact ⟨-1, Or.inr rfl, by norm_num, by norm_num, by nlinarith⟩
    · exact ⟨1, Or.inl rfl, by norm_num, by norm_num, by linarith⟩
  obtain ⟨s, hs_or, hs_sq, hs_abs, hs_pos⟩ := hs_ex
  set c : ℝ := s * coordinateDerivative k0 ρ x0 / 2
  have hc_pos : 0 < c := by positivity
  set M : ℝ := 1 + ∑ j : Fin (n + 1), |coordinateDerivative j ρ x0|
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ j : Fin (n + 1), |coordinateDerivative j ρ x0| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  -- Step 2: By continuity of coordinateDerivative j ρ, choose R > 0 on L^∞ box of radius 2R
  have hcd_cont : ∀ j : Fin (n + 1), Continuous (coordinateDerivative j ρ) := fun j =>
    (hρ1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hR_ex : ∃ R : ℝ, 0 < R ∧
      ∀ y : Space (n + 1), (∀ j : Fin (n + 1), |y j - x0 j| ≤ 2 * R) →
        c ≤ s * coordinateDerivative k0 ρ y ∧ ∀ j : Fin (n + 1), |coordinateDerivative j ρ y| ≤ M := by
    have h1 : ∀ᶠ y in 𝓝 x0, c < s * coordinateDerivative k0 ρ y := by
      have hcont_s : Continuous (fun y => s * coordinateDerivative k0 ρ y) :=
        continuous_const.mul (hcd_cont k0)
      exact hcont_s.continuousAt.eventually (Ioi_mem_nhds (by dsimp [c]; linarith))
    have h2 : ∀ j : Fin (n + 1), ∀ᶠ y in 𝓝 x0, |coordinateDerivative j ρ y| < M := fun j => by
      have hlt : |coordinateDerivative j ρ x0| < M := by
        have hle : |coordinateDerivative j ρ x0| ≤ ∑ i : Fin (n + 1), |coordinateDerivative i ρ x0| :=
          Finset.single_le_sum (f := fun i => |coordinateDerivative i ρ x0|)
            (fun i _ => abs_nonneg _) (Finset.mem_univ j)
        dsimp [M]; linarith
      exact (hcd_cont j).abs.continuousAt.eventually (Iio_mem_nhds hlt)
    have hall : ∀ᶠ y in 𝓝 x0,
        c < s * coordinateDerivative k0 ρ y ∧ ∀ j : Fin (n + 1), |coordinateDerivative j ρ y| < M :=
      h1.and (Filter.eventually_all.mpr h2)
    obtain ⟨ρ_rad, hρ_rad_pos, hball⟩ := Metric.eventually_nhds_iff.mp hall
    set R : ℝ := ρ_rad / (4 * ((n + 1 : ℕ) : ℝ) + 1)
    have hR_pos : 0 < R := by positivity
    refine ⟨R, hR_pos, fun y hy => ?_⟩
    have hdist : dist y x0 < ρ_rad := by
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsum_nn : 0 ≤ ∑ j : Fin (n + 1), |y j - x0 j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
      have hnorm_le : Real.sqrt (∑ j : Fin (n + 1), ‖(y - x0) j‖ ^ 2) ≤ ∑ j : Fin (n + 1), |y j - x0 j| := by
        rw [← Real.sqrt_sq hsum_nn]
        apply Real.sqrt_le_sqrt
        have hsq : ∀ (s0 : Finset (Fin (n + 1))) (f : Fin (n + 1) → ℝ), (∀ j ∈ s0, 0 ≤ f j) →
            ∑ j ∈ s0, (f j) ^ 2 ≤ (∑ j ∈ s0, f j) ^ 2 := by
          intro s0 f hf
          induction s0 using Finset.cons_induction with
          | empty => simp
          | cons k s' hk ih =>
            rw [Finset.sum_cons, Finset.sum_cons]
            have hk0' : 0 ≤ f k := hf k (Finset.mem_cons_self _ _)
            have hs0' : 0 ≤ ∑ j ∈ s', f j := Finset.sum_nonneg fun j hj => hf j (Finset.mem_cons_of_mem hj)
            nlinarith [ih fun j hj => hf j (Finset.mem_cons_of_mem hj)]
        have h1' : ∀ j : Fin (n + 1), ‖(y - x0) j‖ ^ 2 = |y j - x0 j| ^ 2 := fun j => by
          rw [Real.norm_eq_abs]; rfl
        simp_rw [h1']
        exact hsq Finset.univ (fun j => |y j - x0 j|) fun _ _ => abs_nonneg _
      have hsum_le : ∑ j : Fin (n + 1), |y j - x0 j| ≤ ((n + 1 : ℕ) : ℝ) * (2 * R) := by
        calc ∑ j : Fin (n + 1), |y j - x0 j|
            ≤ ∑ _j : Fin (n + 1), (2 * R) := Finset.sum_le_sum fun j _ => hy j
          _ = ((n + 1 : ℕ) : ℝ) * (2 * R) := by simp
      have hlt_rad : ((n + 1 : ℕ) : ℝ) * (2 * R) < ρ_rad := by
        dsimp [R]
        have hden : (0 : ℝ) < 4 * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
        rw [show ((n + 1 : ℕ) : ℝ) * (2 * (ρ_rad / (4 * ((n + 1 : ℕ) : ℝ) + 1))) =
          (2 * ((n + 1 : ℕ) : ℝ) * ρ_rad) / (4 * ((n + 1 : ℕ) : ℝ) + 1) by ring,
          div_lt_iff₀ hden]
        nlinarith
      linarith
    have ⟨hc_lt, hM_lt⟩ := hball hdist
    exact ⟨hc_lt.le, fun j => (hM_lt j).le⟩
  obtain ⟨R, hR_pos, hBbig⟩ := hR_ex
  -- Step 3: Define boxes U = boxSet aU bU and B_int = boxSet aB bB
  set r1 : ℝ := min (R / 2) (c * R / (8 * ((n + 1 : ℕ) : ℝ) * M))
  have hr1_pos : 0 < r1 := lt_min (by positivity) (by positivity)
  have hr1_le_half : r1 ≤ R / 2 := min_le_left _ _
  have hr1_le_grad : r1 ≤ c * R / (8 * ((n + 1 : ℕ) : ℝ) * M) := min_le_right _ _
  -- Vertical interval endpoints in coordinate k0 depending on sign s
  have hint_ex : ∃ a_vert b_vert a_bot b_bot : ℝ,
      a_vert < b_vert ∧ b_vert - a_vert = 3 * R / 2 ∧
      a_bot < b_bot ∧ b_bot - a_bot = R / 2 ∧
      (∀ t : ℝ, t ∈ Ioo a_vert b_vert ↔ -R < s * (t - x0 k0) ∧ s * (t - x0 k0) < R / 2) ∧
      (∀ t : ℝ, t ∈ Ioo a_bot b_bot ↔ -R < s * (t - x0 k0) ∧ s * (t - x0 k0) < -(R / 2)) := by
    rcases hs_or with hs1 | hs1
    · refine ⟨x0 k0 - R, x0 k0 + R / 2, x0 k0 - R, x0 k0 - R / 2, by linarith, by ring,
        by linarith, by ring, ?_, ?_⟩ <;>
        (intro t; simp only [hs1, one_mul, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith)
    · refine ⟨x0 k0 - R / 2, x0 k0 + R, x0 k0 + R / 2, x0 k0 + R, by linarith, by ring,
        by linarith, by ring, ?_, ?_⟩ <;>
        (intro t; simp only [hs1, neg_one_mul, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;> linarith)
  obtain ⟨a_vert, b_vert, a_bot, b_bot, hab_vert, hlen_vert, hab_bot, hlen_bot, hmem_vert_iff, hmem_bot_iff⟩ := hint_ex
  have hbot_sub_vert : Ioo a_bot b_bot ⊆ Ioo a_vert b_vert := fun t ht => by
    rw [hmem_bot_iff] at ht; rw [hmem_vert_iff]; constructor <;> linarith
  let aU : Fin (n + 1) → ℝ := Function.update (fun j => x0 j - r1) k0 a_vert
  let bU : Fin (n + 1) → ℝ := Function.update (fun j => x0 j + r1) k0 b_vert
  let aB : Fin (n + 1) → ℝ := Function.update aU k0 a_bot
  let bB : Fin (n + 1) → ℝ := Function.update bU k0 b_bot
  have habU : ∀ j : Fin (n + 1), aU j < bU j := fun j => by
    by_cases hjk : j = k0
    · rw [hjk]; simp [aU, bU, hab_vert]
    · simp [aU, bU, hjk]; linarith
  have habB : ∀ j : Fin (n + 1), aB j < bB j := fun j => by
    by_cases hjk : j = k0
    · rw [hjk]; simp [aB, bB, hab_bot]
    · simp [aB, bB, aU, bU, hjk]; linarith
  let U : Set (Space (n + 1)) := boxSet aU bU
  let B_int : Set (Space (n + 1)) := boxSet aB bB
  have hB_sub_U : B_int ⊆ U := by
    intro y hy j
    by_cases hjk : j = k0
    · rw [hjk]
      have := hy k0
      simp only [aB, bB, Function.update_self] at this
      simp only [aU, bU, Function.update_self]
      exact hbot_sub_vert this
    · have := hy j
      simpa [aB, bB, Function.update, hjk] using this
  have hx0_U : x0 ∈ U := by
    intro j
    by_cases hjk : j = k0
    · rw [hjk]
      simp only [aU, bU, Function.update_self]
      rw [hmem_vert_iff]; simp only [sub_self, mul_zero]; constructor <;> linarith
    · simp only [aU, bU, Function.update, hjk, dif_neg, not_false_eq_true, Set.mem_Ioo]
      constructor <;> linarith
  -- Check: closure B_int ⊆ Ω (so B_int ⊆ U ∩ Ω and box_poincare applies to B_int!)
  have hB_closure_sub : closure B_int ⊆ Ω := by
    intro y hy
    have hcoords : (∀ j : Fin (n + 1), j ≠ k0 → |y j - x0 j| ≤ r1) ∧
        -R ≤ s * (y k0 - x0 k0) ∧ s * (y k0 - x0 k0) ≤ -(R / 2) := by
      have hclosed : IsClosed {z : Space (n + 1) |
          (∀ j : Fin (n + 1), j ≠ k0 → |z j - x0 j| ≤ r1) ∧
          -R ≤ s * (z k0 - x0 k0) ∧ s * (z k0 - x0 k0) ≤ -(R / 2)} := by
        have hsplit_set : {z : Space (n + 1) |
            (∀ j : Fin (n + 1), j ≠ k0 → |z j - x0 j| ≤ r1) ∧
            -R ≤ s * (z k0 - x0 k0) ∧ s * (z k0 - x0 k0) ≤ -(R / 2)} =
            (⋂ j : Fin (n + 1), ⋂ (_ : j ≠ k0), {z : Space (n + 1) | |z j - x0 j| ≤ r1}) ∩
            ({z : Space (n + 1) | -R ≤ s * (z k0 - x0 k0)} ∩
             {z : Space (n + 1) | s * (z k0 - x0 k0) ≤ -(R / 2)}) := by
          ext z; simp
        rw [hsplit_set]
        refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
        · exact isClosed_iInter fun j => isClosed_iInter fun _ =>
            isClosed_le (((EuclideanSpace.proj j).continuous.sub continuous_const).abs) continuous_const
        · exact isClosed_le continuous_const
            (continuous_const.mul ((EuclideanSpace.proj k0).continuous.sub continuous_const))
        · exact isClosed_le
            (continuous_const.mul ((EuclideanSpace.proj k0).continuous.sub continuous_const))
            continuous_const
      refine closure_minimal (fun z hz => ?_) hclosed hy
      refine ⟨fun j hjk => ?_, ?_⟩
      · have hzj := hz j
        simp only [aB, bB, aU, bU, Function.update, hjk, dif_neg, not_false_eq_true, Set.mem_Ioo] at hzj
        rw [abs_le]; constructor <;> linarith
      · have hzk := hz k0
        simp only [aB, bB, Function.update_self] at hzk
        rw [hmem_bot_iff] at hzk
        exact ⟨hzk.1.le, hzk.2.le⟩
    have hy_big : ∀ j : Fin (n + 1), |y j - x0 j| ≤ 2 * R := fun j => by
      by_cases hjk : j = k0
      · rw [hjk]
        have h1 : |s * (y k0 - x0 k0)| ≤ R := by rw [abs_le]; constructor <;> linarith [hcoords.2.1, hcoords.2.2, hR_pos]
        rw [abs_mul, hs_abs, one_mul] at h1; linarith [hR_pos]
      · linarith [hcoords.1 j hjk, hr1_le_half, hR_pos]
    obtain ⟨t, ht, hmvt⟩ := mvt_c1_segment hρ1 x0 y
    have hξ_big : ∀ j : Fin (n + 1), |(x0 + t • (y - x0)) j - x0 j| ≤ 2 * R := fun j => by
      have heq : (x0 + t • (y - x0)) j - x0 j = t * (y j - x0 j) := by
        change x0.ofLp j + t * (y.ofLp j - x0.ofLp j) - x0.ofLp j = t * (y.ofLp j - x0.ofLp j)
        ring
      rw [heq, abs_mul, abs_of_pos ht.1]
      nlinarith [hy_big j, ht.2, hR_pos, abs_nonneg (y j - x0 j)]
    obtain ⟨hc_ξ, hM_ξ⟩ := hBbig (x0 + t • (y - x0)) hξ_big
    have hρy : ρ y < 0 := by
      have hsplit : ∑ j : Fin (n + 1), (y j - x0 j) * coordinateDerivative j ρ (x0 + t • (y - x0)) =
          (y k0 - x0 k0) * coordinateDerivative k0 ρ (x0 + t • (y - x0)) +
          ∑ j ∈ Finset.univ.erase k0, (y j - x0 j) * coordinateDerivative j ρ (x0 + t • (y - x0)) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
      have hmain : (y k0 - x0 k0) * coordinateDerivative k0 ρ (x0 + t • (y - x0)) ≤ -(c * R / 2) := by
        have hrew : (y k0 - x0 k0) * coordinateDerivative k0 ρ (x0 + t • (y - x0)) =
            (s * (y k0 - x0 k0)) * (s * coordinateDerivative k0 ρ (x0 + t • (y - x0))) := by
          have : s * s = 1 := by nlinarith [hs_sq]
          calc (y k0 - x0 k0) * coordinateDerivative k0 ρ (x0 + t • (y - x0))
              = (s * s) * ((y k0 - x0 k0) * coordinateDerivative k0 ρ (x0 + t • (y - x0))) := by rw [this, one_mul]
            _ = (s * (y k0 - x0 k0)) * (s * coordinateDerivative k0 ρ (x0 + t • (y - x0))) := by ring
        rw [hrew]
        nlinarith [hcoords.2.2, hc_ξ]
      have hrest : ∑ j ∈ Finset.univ.erase k0, (y j - x0 j) * coordinateDerivative j ρ (x0 + t • (y - x0)) ≤
          ((n + 1 : ℕ) : ℝ) * (r1 * M) := by
        calc
          ∑ j ∈ Finset.univ.erase k0, (y j - x0 j) * coordinateDerivative j ρ (x0 + t • (y - x0))
              ≤ ∑ j ∈ Finset.univ.erase k0, |y j - x0 j| * |coordinateDerivative j ρ (x0 + t • (y - x0))| :=
                Finset.sum_le_sum fun j _ => by
                  rw [← abs_mul]; exact le_abs_self _
          _ ≤ ∑ j ∈ Finset.univ.erase k0, r1 * M :=
                Finset.sum_le_sum fun j hj =>
                  mul_le_mul (hcoords.1 j (Finset.ne_of_mem_erase hj)) (hM_ξ j) (abs_nonneg _) hr1_pos.le
          _ ≤ ∑ _j : Fin (n + 1), r1 * M :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
          _ = ((n + 1 : ℕ) : ℝ) * (r1 * M) := by simp
      have hsmall : ((n + 1 : ℕ) : ℝ) * (r1 * M) ≤ c * R / 8 := by
        have hpos_den : 0 < 8 * ((n + 1 : ℕ) : ℝ) * M := by positivity
        have hmul := mul_le_mul_of_nonneg_left hr1_le_grad (show 0 ≤ ((n + 1 : ℕ) : ℝ) * M by positivity)
        have hcalc : ((n + 1 : ℕ) : ℝ) * M * (c * R / (8 * ((n + 1 : ℕ) : ℝ) * M)) = c * R / 8 := by
          field_simp [hpos_den.ne']
        nlinarith
      nlinarith [hρx0, hmvt, hsplit, hmain, hrest, hsmall, hc_pos, hR_pos]
    rw [hΩ_eq]; exact hρy
  have hB_sub_Ω : B_int ⊆ Ω := subset_closure.trans hB_closure_sub
  exact ⟨ρ, k0, s, c, M, R, r1, a_vert, b_vert, a_bot, b_bot,
    hρ1, hΩ_eq, hs_or, hs_sq, hs_abs, hc_pos, hM_pos, hR_pos, hr1_pos, hr1_le_half,
    hBbig, hab_vert, hlen_vert, hab_bot, hlen_bot, hmem_vert_iff, hmem_bot_iff,
    hbot_sub_vert, hB_sub_Ω⟩

private lemma boundary_box_cone {n : ℕ} {Ω : Set (Space (n + 1))} {ρ : Space (n + 1) → ℝ}
    {x0 : Space (n + 1)} {k0 : Fin (n + 1)} {s c M R r1 a_vert b_vert : ℝ}
    (hρ1 : ContDiff ℝ 1 ρ) (hΩ_eq : Ω = {x | ρ x < 0})
    (hs_sq : s ^ 2 = 1) (hs_abs : |s| = 1)
    (hc_pos : 0 < c) (hM_pos : 0 < M) (_hR_pos : 0 < R) (hr1_le_half : r1 ≤ R / 2)
    (hBbig : ∀ y : Space (n + 1), (∀ j : Fin (n + 1), |y j - x0 j| ≤ 2 * R) →
      c ≤ s * coordinateDerivative k0 ρ y ∧ ∀ j : Fin (n + 1), |coordinateDerivative j ρ y| ≤ M)
    (hmem_vert_iff : ∀ t : ℝ, t ∈ Ioo a_vert b_vert ↔ -R < s * (t - x0 k0) ∧ s * (t - x0 k0) < R / 2) :
    let aU : Fin (n + 1) → ℝ := Function.update (fun j => x0 j - r1) k0 a_vert
    let bU : Fin (n + 1) → ℝ := Function.update (fun j => x0 j + r1) k0 b_vert
    ∃ ε_cone : ℝ, 0 < ε_cone ∧ ε_cone ≤ 1 / 2 ∧
      ∀ δ : ℝ, 0 < δ → δ ≤ R / 2 → ∀ x ∈ boxSet aU bU ∩ Ω,
        Metric.closedBall (x + (-s * δ) • EuclideanSpace.single k0 (1 : ℝ)) (ε_cone * δ) ⊆ Ω := by
  intro aU bU
  set ε_cone : ℝ := min (1 / 2 : ℝ) (c / (4 * ((n + 1 : ℕ) : ℝ) * M))
  have hεc_pos : 0 < ε_cone := lt_min (by positivity) (by positivity)
  have hεc_half : ε_cone ≤ 1 / 2 := min_le_left _ _
  have hεc_grad : ε_cone ≤ c / (4 * ((n + 1 : ℕ) : ℝ) * M) := min_le_right _ _
  refine ⟨ε_cone, hεc_pos, hεc_half, ?_⟩
  intro δ hδ_pos hδ_le x ⟨hxU, hxΩ⟩ y hy
  set v0 : Space (n + 1) := (-s * δ) • EuclideanSpace.single k0 (1 : ℝ)
  set z : Space (n + 1) := y - x
  have hz_ball : ‖z - v0‖ ≤ ε_cone * δ := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have heq : z - v0 = y - (x + v0) := (sub_add_eq_sub_sub y x v0).symm
    rwa [heq]
  have hcoord_le : ∀ j : Fin (n + 1), |z j - v0 j| ≤ ε_cone * δ := fun j => by
    have h1 : ‖(z - v0) j‖ ≤ ‖z - v0‖ := PiLp.norm_apply_le (z - v0) j
    rw [Real.norm_eq_abs] at h1
    exact h1.trans hz_ball
  have hx_big : ∀ j : Fin (n + 1), |x j - x0 j| ≤ R := fun j => by
    by_cases hjk : j = k0
    · rw [hjk]
      have hx0k := hxU k0; simp only [aU, bU, Function.update_self] at hx0k
      rw [hmem_vert_iff] at hx0k
      have ha : |s * (x k0 - x0 k0)| ≤ R := by rw [abs_le]; constructor <;> linarith [hx0k.1, hx0k.2]
      rwa [abs_mul, hs_abs, one_mul] at ha
    · have hxj := hxU j
      simp only [aU, bU, Function.update, hjk, dif_neg, not_false_eq_true, Set.mem_Ioo] at hxj
      rw [abs_le]; constructor <;> linarith [hr1_le_half]
  have hz_bound : ∀ j : Fin (n + 1), |z j| ≤ R := fun j => by
    have hv0_le : |v0 j| ≤ δ := by
      change |((-s * δ) • EuclideanSpace.single k0 (1 : ℝ)).ofLp j| ≤ δ
      simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
      by_cases hjk : j = k0
      · rw [hjk]; simp [abs_mul, hs_abs, abs_of_pos hδ_pos]
      · simp [hjk, hδ_pos.le]
    have hcj := hcoord_le j
    have h1 : |z j| ≤ |z j - v0 j| + |v0 j| := by
      calc |z j| = |(z j - v0 j) + v0 j| := by ring_nf
        _ ≤ |z j - v0 j| + |v0 j| := abs_add_le _ _
    have hεd : ε_cone * δ ≤ (1 / 2) * δ := mul_le_mul_of_nonneg_right hεc_half hδ_pos.le
    linarith
  obtain ⟨θ, hθ, hmvt⟩ := mvt_c1_segment hρ1 x y
  have hξ_big : ∀ j : Fin (n + 1), |(x + θ • (y - x)) j - x0 j| ≤ 2 * R := fun j => by
    have heq : (x + θ • (y - x)) j - x0 j = (x j - x0 j) + θ * z j := by
      change x.ofLp j + θ * (y.ofLp j - x.ofLp j) - x0.ofLp j = (x.ofLp j - x0.ofLp j) + θ * (y.ofLp j - x.ofLp j)
      ring
    rw [heq]
    have hθz : θ * |z j| ≤ 1 * R :=
      mul_le_mul hθ.2.le (hz_bound j) (abs_nonneg _) zero_le_one
    calc |(x j - x0 j) + θ * z j| ≤ |x j - x0 j| + |θ * z j| := abs_add_le _ _
      _ = |x j - x0 j| + θ * |z j| := by rw [abs_mul, abs_of_pos hθ.1]
      _ ≤ R + 1 * R := add_le_add (hx_big j) hθz
      _ = 2 * R := by ring
  obtain ⟨hc_ξ, hM_ξ⟩ := hBbig _ hξ_big
  have hzk0 : s * z k0 ≤ -(δ / 2) := by
    have hv0k : v0 k0 = -s * δ := by
      change ((-s * δ) • EuclideanSpace.single k0 (1 : ℝ)).ofLp k0 = -s * δ
      simp
    have h1 : |z k0 - (-s * δ)| ≤ ε_cone * δ := by simpa [hv0k] using hcoord_le k0
    have h2 : |s * (z k0 - (-s * δ))| ≤ ε_cone * δ := by rwa [abs_mul, hs_abs, one_mul]
    have h3 : s * (z k0 - (-s * δ)) = s * z k0 + δ := by
      have hss : s * s = 1 := by nlinarith [hs_sq]
      calc s * (z k0 - (-s * δ)) = s * z k0 + (s * s) * δ := by ring
        _ = s * z k0 + δ := by rw [hss, one_mul]
    rw [h3, abs_le] at h2
    have hεd : ε_cone * δ ≤ (1 / 2) * δ := mul_le_mul_of_nonneg_right hεc_half hδ_pos.le
    linarith [h2.2]
  have hsplit : ∑ j : Fin (n + 1), (y j - x j) * coordinateDerivative j ρ (x + θ • (y - x)) =
      z k0 * coordinateDerivative k0 ρ (x + θ • (y - x)) +
      ∑ j ∈ Finset.univ.erase k0, z j * coordinateDerivative j ρ (x + θ • (y - x)) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k0)]
    rfl
  have hmain : z k0 * coordinateDerivative k0 ρ (x + θ • (y - x)) ≤ -(c * δ / 2) := by
    have hrew : z k0 * coordinateDerivative k0 ρ (x + θ • (y - x)) =
        (s * z k0) * (s * coordinateDerivative k0 ρ (x + θ • (y - x))) := by
      have hss : s * s = 1 := by nlinarith [hs_sq]
      calc z k0 * coordinateDerivative k0 ρ (x + θ • (y - x))
          = (s * s) * (z k0 * coordinateDerivative k0 ρ (x + θ • (y - x))) := by rw [hss, one_mul]
        _ = (s * z k0) * (s * coordinateDerivative k0 ρ (x + θ • (y - x))) := by ring
    rw [hrew]
    have hneg : s * z k0 ≤ 0 := by linarith [hzk0, hδ_pos]
    have h1 : (s * z k0) * (s * coordinateDerivative k0 ρ (x + θ • (y - x))) ≤ (s * z k0) * c :=
      mul_le_mul_of_nonpos_left hc_ξ hneg
    have h2 : (s * z k0) * c ≤ -(δ / 2) * c := mul_le_mul_of_nonneg_right hzk0 hc_pos.le
    linarith
  have hrest : ∑ j ∈ Finset.univ.erase k0, z j * coordinateDerivative j ρ (x + θ • (y - x)) ≤
      ((n + 1 : ℕ) : ℝ) * (ε_cone * δ * M) := by
    calc
      ∑ j ∈ Finset.univ.erase k0, z j * coordinateDerivative j ρ (x + θ • (y - x))
          ≤ ∑ j ∈ Finset.univ.erase k0, |z j| * |coordinateDerivative j ρ (x + θ • (y - x))| :=
            Finset.sum_le_sum fun j _ => by rw [← abs_mul]; exact le_abs_self _
      _ ≤ ∑ j ∈ Finset.univ.erase k0, (ε_cone * δ) * M :=
            Finset.sum_le_sum fun j hj => by
              have hne : j ≠ k0 := Finset.ne_of_mem_erase hj
              have hv0j : v0 j = 0 := by
                change ((-s * δ) • EuclideanSpace.single k0 (1 : ℝ)).ofLp j = 0
                simp [hne]
              have hzj : |z j| ≤ ε_cone * δ := by simpa [hv0j] using hcoord_le j
              exact mul_le_mul hzj (hM_ξ j) (abs_nonneg _) (by positivity)
      _ ≤ ∑ _j : Fin (n + 1), (ε_cone * δ) * M :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => by positivity
      _ = ((n + 1 : ℕ) : ℝ) * (ε_cone * δ * M) := by simp
  have hsmall : ((n + 1 : ℕ) : ℝ) * (ε_cone * δ * M) ≤ c * δ / 4 := by
    have hpos_den : 0 < 4 * ((n + 1 : ℕ) : ℝ) * M := by positivity
    have hmul := mul_le_mul_of_nonneg_left hεc_grad (show 0 ≤ ((n + 1 : ℕ) : ℝ) * δ * M by positivity)
    have hcalc : ((n + 1 : ℕ) : ℝ) * δ * M * (c / (4 * ((n + 1 : ℕ) : ℝ) * M)) = c * δ / 4 := by
      field_simp [hpos_den.ne']
    linarith [show ((n + 1 : ℕ) : ℝ) * (ε_cone * δ * M) = ((n + 1 : ℕ) : ℝ) * δ * M * ε_cone by ring]
  rw [hΩ_eq] at hxΩ ⊢
  change ρ x < 0 at hxΩ
  change ρ y < 0
  have hcd_pos : 0 < c * δ := mul_pos hc_pos hδ_pos
  linarith [hmvt, hsplit, hmain, hrest, hsmall, hcd_pos]

private lemma boundary_box_geometry {n : ℕ} {Ω : Set (Space (n + 1))}
    (hΩ : IsC31Domain Ω) {x0 : Space (n + 1)} (hx0 : x0 ∈ frontier Ω) :
    ∃ (k0 : Fin (n + 1)) (s R a_vert b_vert a_bot b_bot ε_cone : ℝ)
      (aU bU : Fin (n + 1) → ℝ),
      |s| = 1 ∧ 0 < R ∧ a_vert < b_vert ∧ b_vert - a_vert = 3 * R / 2 ∧
      a_bot < b_bot ∧ b_bot - a_bot = R / 2 ∧ Ioo a_bot b_bot ⊆ Ioo a_vert b_vert ∧
      0 < ε_cone ∧ ε_cone ≤ 1 / 2 ∧
      (∀ j, aU j < bU j) ∧ aU k0 = a_vert ∧ bU k0 = b_vert ∧
      x0 ∈ boxSet aU bU ∧
      boxSet (Function.update aU k0 a_bot) (Function.update bU k0 b_bot) ⊆ Ω ∧
      (∀ x ∈ boxSet aU bU ∩ Ω, ∀ t ∈ Ioo a_bot b_bot, ∀ τ ∈ Set.uIcc t (x k0),
        updateCoord x k0 τ ∈ boxSet aU bU ∩ Ω) ∧
      (∀ δ : ℝ, 0 < δ → δ ≤ R / 2 → ∀ x ∈ boxSet aU bU ∩ Ω,
        Metric.closedBall (x + (-s * δ) • EuclideanSpace.single k0 (1 : ℝ)) (ε_cone * δ) ⊆ Ω) := by
  obtain ⟨ρ, k0, s, c, M, R, r1, a_vert, b_vert, a_bot, b_bot,
    hρ1, hΩ_eq, hs_or, hs_sq, hs_abs, hc_pos, hM_pos, hR_pos, hr1_pos, hr1_le_half,
    hBbig, hab_vert, hlen_vert, hab_bot, hlen_bot, hmem_vert_iff, hmem_bot_iff,
    hbot_sub_vert, hB_sub_Ω⟩ := boundary_box_setup hΩ hx0
  let aU : Fin (n + 1) → ℝ := Function.update (fun j => x0 j - r1) k0 a_vert
  let bU : Fin (n + 1) → ℝ := Function.update (fun j => x0 j + r1) k0 b_vert
  let U : Set (Space (n + 1)) := boxSet aU bU
  have habU : ∀ j : Fin (n + 1), aU j < bU j := fun j => by
    by_cases hjk : j = k0
    · rw [hjk]; simp [aU, bU, hab_vert]
    · simp [aU, bU, hjk]; linarith
  have hx0_U : x0 ∈ U := by
    intro j
    by_cases hjk : j = k0
    · rw [hjk]
      simp only [aU, bU, Function.update_self]
      rw [hmem_vert_iff]; simp only [sub_self, mul_zero]; constructor <;> linarith
    · simp only [aU, bU, Function.update, hjk, dif_neg, not_false_eq_true, Set.mem_Ioo]
      constructor <;> linarith
  -- Step 4: Vertical segment property: for x ∈ U ∩ Ω and t ∈ Ioo a_bot b_bot, the entire segment
  -- between t and x k0 stays in U ∩ Ω!
  have hver_seg : ∀ x ∈ U ∩ Ω, ∀ t ∈ Ioo a_bot b_bot,
      ∀ τ ∈ Set.uIcc t (x k0), updateCoord x k0 τ ∈ U ∩ Ω := by
    intro x ⟨hxU, hxΩ⟩ t ht τ hτ
    have hx_vert : -R < s * (x k0 - x0 k0) ∧ s * (x k0 - x0 k0) < R / 2 := by
      have := hxU k0; simp only [aU, bU, Function.update_self] at this
      rwa [hmem_vert_iff] at this
    have ht_bot : -R < s * (t - x0 k0) ∧ s * (t - x0 k0) < -(R / 2) := (hmem_bot_iff t).mp ht
    have hτ_vert : -R < s * (τ - x0 k0) ∧ s * (τ - x0 k0) < R / 2 := by
      rcases Set.mem_uIcc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases hs_or with hs1 | hs1 <;> (simp only [hs1, one_mul, neg_one_mul] at hx_vert ht_bot ⊢; constructor <;> linarith)
      · rcases hs_or with hs1 | hs1 <;> (simp only [hs1, one_mul, neg_one_mul] at hx_vert ht_bot ⊢; constructor <;> linarith)
    have hτU : updateCoord x k0 τ ∈ U := by
      intro j
      by_cases hjk : j = k0
      · rw [hjk]
        simp only [updateCoord, Function.update_self, aU, bU]
        exact (hmem_vert_iff τ).mpr hτ_vert
      · have := hxU j
        simpa [updateCoord, Function.update, hjk] using this
    refine ⟨hτU, ?_⟩
    by_cases hbot_τ : s * (τ - x0 k0) < -(R / 2)
    · -- lies inside B_int ⊆ Ω!
      refine hB_sub_Ω fun j => ?_
      by_cases hjk : j = k0
      · rw [hjk]
        simp only [updateCoord, Function.update_self]
        exact (hmem_bot_iff τ).mpr ⟨hτ_vert.1, hbot_τ⟩
      · have := hxU j
        simpa [updateCoord, aU, bU, Function.update, hjk] using this
    · -- then s * (τ - x0 k0) ≥ -(R/2) > s * (t - x0 k0), so s * (τ - x0 k0) ≤ s * (x k0 - x0 k0)!
      have hle_x : s * (τ - x0 k0) ≤ s * (x k0 - x0 k0) := by
        rcases Set.mem_uIcc.mp hτ with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hs_or with hs1 | hs1 <;> (simp only [hs1, one_mul, neg_one_mul] at hbot_τ ht_bot ⊢; linarith)
        · rcases hs_or with hs1 | hs1 <;> (simp only [hs1, one_mul, neg_one_mul] at hbot_τ ht_bot ⊢; linarith)
      -- MVT vertically from x to updateCoord x k0 τ
      obtain ⟨θ, hθ, hmvt⟩ := mvt_c1_segment hρ1 x (updateCoord x k0 τ)
      have hξ_big : ∀ j : Fin (n + 1), |(x + θ • (updateCoord x k0 τ - x)) j - x0 j| ≤ 2 * R := by
        intro j
        by_cases hjk : j = k0
        · rw [hjk]
          have heq : (x + θ • (updateCoord x k0 τ - x)) k0 - x0 k0 =
              (1 - θ) * (x k0 - x0 k0) + θ * (τ - x0 k0) := by
            simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply,
              Pi.smul_apply, Pi.sub_apply, smul_eq_mul, updateCoord, Function.update_self]
            ring
          have h1 : |x k0 - x0 k0| ≤ R := by
            have ha : |s * (x k0 - x0 k0)| ≤ R := by rw [abs_le]; constructor <;> linarith [hx_vert.1, hx_vert.2, hR_pos]
            rwa [abs_mul, hs_abs, one_mul] at ha
          have h2 : |τ - x0 k0| ≤ R := by
            have ha : |s * (τ - x0 k0)| ≤ R := by rw [abs_le]; constructor <;> linarith [hτ_vert.1, hτ_vert.2, hR_pos]
            rwa [abs_mul, hs_abs, one_mul] at ha
          rw [heq]
          calc |(1 - θ) * (x k0 - x0 k0) + θ * (τ - x0 k0)|
              ≤ |(1 - θ) * (x k0 - x0 k0)| + |θ * (τ - x0 k0)| := abs_add_le _ _
            _ = (1 - θ) * |x k0 - x0 k0| + θ * |τ - x0 k0| := by
                rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hθ.2), abs_of_pos hθ.1]
            _ ≤ (1 - θ) * R + θ * R := add_le_add (mul_le_mul_of_nonneg_left h1 (sub_pos.mpr hθ.2).le)
                (mul_le_mul_of_nonneg_left h2 hθ.1.le)
            _ ≤ 2 * R := by linarith
        · have heq : (x + θ • (updateCoord x k0 τ - x)) j - x0 j = x j - x0 j := by
            simp [updateCoord, Function.update, hjk]
          rw [heq]
          have hxj := hxU j
          simp only [aU, bU, Function.update, hjk, dif_neg, not_false_eq_true, Set.mem_Ioo] at hxj
          rw [abs_le]; constructor <;> linarith [hr1_le_half]
      obtain ⟨hc_ξ, _⟩ := hBbig _ hξ_big
      have hsum_only : ∑ j : Fin (n + 1), ((updateCoord x k0 τ) j - x j) *
            coordinateDerivative j ρ (x + θ • (updateCoord x k0 τ - x)) =
          (τ - x k0) * coordinateDerivative k0 ρ (x + θ • (updateCoord x k0 τ - x)) := by
        rw [Finset.sum_eq_single k0]
        · simp [updateCoord]
        · intro j _ hjk; simp [updateCoord, Function.update, hjk]
        · intro hk; exact (hk (Finset.mem_univ k0)).elim
      have hnonpos : (τ - x k0) * coordinateDerivative k0 ρ (x + θ • (updateCoord x k0 τ - x)) ≤ 0 := by
        have hrew : (τ - x k0) * coordinateDerivative k0 ρ (x + θ • (updateCoord x k0 τ - x)) =
            (s * (τ - x0 k0) - s * (x k0 - x0 k0)) *
            (s * coordinateDerivative k0 ρ (x + θ • (updateCoord x k0 τ - x))) := by
          have hss : s * s = 1 := by nlinarith [hs_sq]
          calc (τ - x k0) * coordinateDerivative k0 ρ (x + θ • (updateCoord x k0 τ - x))
              = (s * s) * ((τ - x k0) * coordinateDerivative k0 ρ (x + θ • (updateCoord x k0 τ - x))) := by rw [hss, one_mul]
            _ = (s * (τ - x0 k0) - s * (x k0 - x0 k0)) *
                (s * coordinateDerivative k0 ρ (x + θ • (updateCoord x k0 τ - x))) := by ring
        rw [hrew]
        exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle_x) (hc_pos.le.trans hc_ξ)
      rw [hΩ_eq] at hxΩ ⊢
      change ρ x < 0 at hxΩ
      change ρ (updateCoord x k0 τ) < 0
      linarith [hmvt, hsum_only, hnonpos]
  obtain ⟨ε_cone, hεc_pos, hεc_half, hcone⟩ :=
    boundary_box_cone hρ1 hΩ_eq hs_sq hs_abs hc_pos hM_pos hR_pos hr1_le_half hBbig hmem_vert_iff
  exact ⟨k0, s, R, a_vert, b_vert, a_bot, b_bot, ε_cone, aU, bU,
    hs_abs, hR_pos, hab_vert, hlen_vert, hab_bot, hlen_bot, hbot_sub_vert,
    hεc_pos, hεc_half, habU, by simp [aU], by simp [bU], hx0_U, hB_sub_Ω, hver_seg, hcone⟩

private lemma boundary_poincare_smooth {n : ℕ} {Ω : Set (Space (n + 1))}
    (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (k0 : Fin (n + 1)) (R a_vert b_vert a_bot b_bot : ℝ)
    (aU bU : Fin (n + 1) → ℝ)
    (hR_pos : 0 < R) (hab_vert : a_vert < b_vert) (hlen_vert : b_vert - a_vert = 3 * R / 2)
    (hab_bot : a_bot < b_bot) (hlen_bot : b_bot - a_bot = R / 2)
    (hbot_sub_vert : Ioo a_bot b_bot ⊆ Ioo a_vert b_vert)
    (habU : ∀ j, aU j < bU j) (haU_k0 : aU k0 = a_vert) (hbU_k0 : bU k0 = b_vert)
    (hB_sub_Ω : boxSet (Function.update aU k0 a_bot) (Function.update bU k0 b_bot) ⊆ Ω)
    (hver_seg : ∀ x ∈ boxSet aU bU ∩ Ω, ∀ t ∈ Ioo a_bot b_bot, ∀ τ ∈ Set.uIcc t (x k0),
      updateCoord x k0 τ ∈ boxSet aU bU ∩ Ω)
    {u : Space (n + 1) → ℝ} (hu_diff : ∀ x : Space (n + 1), HasFDerivAt u (fderiv ℝ u x) x)
    (hu_cont : Continuous u) (hdu_cont : ∀ j : Fin (n + 1), Continuous (coordinateDerivative j u))
    {E : ℝ} (hgrad_le : ∀ j : Fin (n + 1), (∫ q in boxSet aU bU ∩ Ω, (coordinateDerivative j u q) ^ 2) ≤ E) :
    (∫ x in boxSet aU bU ∩ Ω, (u x - setAvg (boxSet aU bU ∩ Ω) u) ^ 2) ≤
      (2 * (3 * R / 2) ^ 2 +
        6 * ((((n + 1 : ℕ) : ℝ) / 2) * ∑ j : Fin (n + 1),
          (Function.update bU k0 b_bot j - Function.update aU k0 a_bot j) ^ 2)) * E := by
  let aB : Fin (n + 1) → ℝ := Function.update aU k0 a_bot
  let bB : Fin (n + 1) → ℝ := Function.update bU k0 b_bot
  have habB : ∀ j : Fin (n + 1), aB j < bB j := fun j => by
    by_cases hjk : j = k0
    · rw [hjk]; simp [aB, bB, hab_bot]
    · simp [aB, bB, hjk, habU j]
  let U : Set (Space (n + 1)) := boxSet aU bU
  let B_int : Set (Space (n + 1)) := boxSet aB bB
  have hU_open : IsOpen U := isOpen_boxSet aU bU
  have hUΩ_open : IsOpen (U ∩ Ω) := hU_open.inter hopen
  have hUΩ_fin : volume (U ∩ Ω) < ⊤ := (hbdd.subset Set.inter_subset_right).measure_lt_top
  have : IsFiniteMeasure (volume.restrict (U ∩ Ω)) := ⟨by rw [Measure.restrict_apply_univ]; exact hUΩ_fin⟩
  have hB_sub_U : B_int ⊆ U := by
    intro y hy j
    by_cases hjk : j = k0
    · rw [hjk]
      have := hy k0
      simp only [aB, bB, Function.update_self] at this
      rw [haU_k0, hbU_k0]
      exact hbot_sub_vert this
    · have := hy j
      simpa [aB, bB, Function.update, hjk] using this
  have hcomp_U : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (isBounded_boxSet aU bU).closure
  have hu_UΩ_memLp : MemLp u 2 (volume.restrict (U ∩ Ω)) := by
    obtain ⟨Mu, hMu⟩ := hcomp_U.exists_bound_of_continuousOn hu_cont.continuousOn
    have : IsFiniteMeasure (volume.restrict (U ∩ Ω)) := ⟨by rw [Measure.restrict_apply_univ]; exact hUΩ_fin⟩
    exact MemLp.of_bound hu_cont.aestronglyMeasurable Mu
      ((ae_restrict_iff' hUΩ_open.measurableSet).mpr (Filter.Eventually.of_forall fun x hx =>
        hMu x (subset_closure hx.1)))
  set C_B : ℝ := (((n + 1 : ℕ) : ℝ) / 2) * ∑ j : Fin (n + 1), (bB j - aB j) ^ 2
  set mB : ℝ := setAvg B_int u
  have hvar_mB : (∫ x in U ∩ Ω, (u x - setAvg (U ∩ Ω) u) ^ 2) ≤ ∫ x in U ∩ Ω, (u x - mB) ^ 2 :=
    variance_le_const hUΩ_fin hu_UΩ_memLp mB
  let Gvert : Space (n + 1) → ℝ := (U ∩ Ω).indicator (fun p => (coordinateDerivative k0 u p) ^ 2)
  have hpt_u : ∀ x ∈ U ∩ Ω, (u x - mB) ^ 2 ≤
      2 * (3 * R / 2) * (∫ τ in Ioo a_vert b_vert, Gvert (updateCoord x k0 τ)) +
      (4 / R) * ∫ t in Ioo a_bot b_bot, (u (updateCoord x k0 t) - mB) ^ 2 := by
    intro x hx
    have hcont_line : Continuous (fun τ : ℝ => updateCoord x k0 τ) := by
      have heq : (fun τ : ℝ => updateCoord x k0 τ) =
          fun τ => x + (τ - x k0) • EuclideanSpace.single k0 (1 : ℝ) :=
        funext fun τ => updateCoord_eq_add x k0 τ
      rw [heq]; exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)
    have hfor_t : ∀ t ∈ Ioo a_bot b_bot, (u x - mB) ^ 2 ≤
        2 * (3 * R / 2) * (∫ τ in Ioo a_vert b_vert, Gvert (updateCoord x k0 τ)) +
        2 * (u (updateCoord x k0 t) - mB) ^ 2 := by
      intro t ht
      have htri : (u x - mB) ^ 2 ≤ 2 * (u x - u (updateCoord x k0 t)) ^ 2 +
          2 * (u (updateCoord x k0 t) - mB) ^ 2 := by
        nlinarith [sq_nonneg ((u x - u (updateCoord x k0 t)) - (u (updateCoord x k0 t) - mB))]
      have hftc : (∫ τ in t..(x k0), coordinateDerivative k0 u (updateCoord x k0 τ)) =
          u x - u (updateCoord x k0 t) := by
        have hupd_self : updateCoord x k0 (x k0) = x := by
          ext j; by_cases hjk : j = k0 <;> simp [updateCoord, hjk]
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (a := t) (b := x k0)
          (f := fun τ => u (updateCoord x k0 τ))
          (f' := fun τ => coordinateDerivative k0 u (updateCoord x k0 τ))
          (fun τ _ => hasDerivAt_comp_updateCoord x k0 τ (hu_diff _))
          (((hdu_cont k0).comp hcont_line).intervalIntegrable _ _)
        rwa [hupd_self] at h
      have habs_le : |u x - u (updateCoord x k0 t)| ≤
          ∫ τ in Ioo a_vert b_vert, (U ∩ Ω).indicator (fun p => |coordinateDerivative k0 u p|) (updateCoord x k0 τ) := by
        rw [← hftc]
        have hInt_ind : IntegrableOn (fun τ => (U ∩ Ω).indicator (fun p => |coordinateDerivative k0 u p|) (updateCoord x k0 τ))
            (Ioo a_vert b_vert) volume := by
          have hmeas : AEStronglyMeasurable (fun τ => (U ∩ Ω).indicator (fun p => |coordinateDerivative k0 u p|) (updateCoord x k0 τ))
              (volume.restrict (Ioo a_vert b_vert)) :=
            (((hdu_cont k0).abs.measurable.indicator hUΩ_open.measurableSet).comp hcont_line.measurable).aestronglyMeasurable
          have hdom : IntegrableOn (fun τ => |coordinateDerivative k0 u (updateCoord x k0 τ)|) (Ioo a_vert b_vert) volume :=
            (((hdu_cont k0).abs.comp hcont_line).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
          refine hdom.mono' hmeas (Filter.Eventually.of_forall fun τ => ?_)
          by_cases hmem : updateCoord x k0 τ ∈ U ∩ Ω
          · simp [Set.indicator_of_mem hmem]
          · simp [Set.indicator_of_notMem hmem]
        have hx_mem : x k0 ∈ Ioo a_vert b_vert := by
          have hxk := hx.1 k0; rwa [haU_k0, hbU_k0] at hxk
        have ht_mem : t ∈ Ioo a_vert b_vert := hbot_sub_vert ht
        rcases le_total t (x k0) with hle | hle
        · rw [intervalIntegral.integral_of_le hle]
          calc
            |∫ τ in Ioc t (x k0), coordinateDerivative k0 u (updateCoord x k0 τ)|
                ≤ ∫ τ in Ioc t (x k0), |coordinateDerivative k0 u (updateCoord x k0 τ)| := abs_integral_le_integral_abs
            _ = ∫ τ in Ioc t (x k0), (U ∩ Ω).indicator (fun p => |coordinateDerivative k0 u p|) (updateCoord x k0 τ) :=
                  setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by
                    have hmem := hver_seg x hx t ht τ (Set.mem_uIcc.mpr (Or.inl ⟨hτ.1.le, hτ.2⟩))
                    rw [Set.indicator_of_mem hmem]
            _ ≤ ∫ τ in Ioo a_vert b_vert, (U ∩ Ω).indicator (fun p => |coordinateDerivative k0 u p|) (updateCoord x k0 τ) :=
                  setIntegral_mono_set hInt_ind
                    (Filter.Eventually.of_forall fun τ => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _)
                    (Filter.Eventually.of_forall fun τ hτ => ⟨lt_of_lt_of_le ht_mem.1 hτ.1.le, lt_of_le_of_lt hτ.2 hx_mem.2⟩)
        · rw [intervalIntegral.integral_symm, abs_neg, intervalIntegral.integral_of_le hle]
          calc
            |∫ τ in Ioc (x k0) t, coordinateDerivative k0 u (updateCoord x k0 τ)|
                ≤ ∫ τ in Ioc (x k0) t, |coordinateDerivative k0 u (updateCoord x k0 τ)| := abs_integral_le_integral_abs
            _ = ∫ τ in Ioc (x k0) t, (U ∩ Ω).indicator (fun p => |coordinateDerivative k0 u p|) (updateCoord x k0 τ) :=
                  setIntegral_congr_fun measurableSet_Ioc fun τ hτ => by
                    have hmem := hver_seg x hx t ht τ (Set.mem_uIcc.mpr (Or.inr ⟨hτ.1.le, hτ.2⟩))
                    rw [Set.indicator_of_mem hmem]
            _ ≤ ∫ τ in Ioo a_vert b_vert, (U ∩ Ω).indicator (fun p => |coordinateDerivative k0 u p|) (updateCoord x k0 τ) :=
                  setIntegral_mono_set hInt_ind
                    (Filter.Eventually.of_forall fun τ => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _)
                    (Filter.Eventually.of_forall fun τ hτ => ⟨lt_of_lt_of_le hx_mem.1 hτ.1.le, lt_of_le_of_lt hτ.2 ht_mem.2⟩)
      have hcs1d : (∫ τ in Ioo a_vert b_vert,
          (U ∩ Ω).indicator (fun p => |coordinateDerivative k0 u p|) (updateCoord x k0 τ)) ^ 2 ≤
          (3 * R / 2) * ∫ τ in Ioo a_vert b_vert, Gvert (updateCoord x k0 τ) := by
        let f1 : ℝ → ℝ := fun τ => (U ∩ Ω).indicator (fun p => |coordinateDerivative k0 u p|) (updateCoord x k0 τ)
        have hf1_sq : ∀ τ : ℝ, (f1 τ) ^ 2 = Gvert (updateCoord x k0 τ) := fun τ => by
          dsimp [f1, Gvert]
          by_cases hmem : updateCoord x k0 τ ∈ U ∩ Ω
          · simp [Set.indicator_of_mem hmem, sq_abs]
          · simp [Set.indicator_of_notMem hmem]
        have hf1_int : IntegrableOn f1 (Ioo a_vert b_vert) volume := by
          have hmeas : AEStronglyMeasurable f1 (volume.restrict (Ioo a_vert b_vert)) :=
            (((hdu_cont k0).abs.measurable.indicator hUΩ_open.measurableSet).comp hcont_line.measurable).aestronglyMeasurable
          have hdom : IntegrableOn (fun τ => |coordinateDerivative k0 u (updateCoord x k0 τ)|) (Ioo a_vert b_vert) volume :=
            (((hdu_cont k0).abs.comp hcont_line).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
          refine hdom.mono' hmeas (Filter.Eventually.of_forall fun τ => ?_)
          dsimp [f1]
          by_cases hmem : updateCoord x k0 τ ∈ U ∩ Ω
          · simp [Set.indicator_of_mem hmem]
          · simp [Set.indicator_of_notMem hmem]
        have hf1_sq_int : IntegrableOn (fun τ => (f1 τ) ^ 2) (Ioo a_vert b_vert) volume := by
          have hmeas : AEStronglyMeasurable (fun τ => (f1 τ) ^ 2) (volume.restrict (Ioo a_vert b_vert)) :=
            hf1_int.aestronglyMeasurable.pow 2
          have hdom : IntegrableOn (fun τ => (coordinateDerivative k0 u (updateCoord x k0 τ)) ^ 2) (Ioo a_vert b_vert) volume :=
            ((((hdu_cont k0).comp hcont_line).pow 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
          refine hdom.mono' hmeas (Filter.Eventually.of_forall fun τ => ?_)
          rw [hf1_sq τ]
          dsimp [Gvert]
          by_cases hmem : updateCoord x k0 τ ∈ U ∩ Ω
          · simp [Set.indicator_of_mem hmem]
          · simp [Set.indicator_of_notMem hmem, sq_nonneg]
        have hvol : (volume (Ioo a_vert b_vert)).toReal = 3 * R / 2 := by
          rw [Real.volume_Ioo, hlen_vert, ENNReal.toReal_ofReal (by positivity)]
        have : IsFiniteMeasure (volume.restrict (Ioo a_vert b_vert)) :=
          ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
        set avg1 : ℝ := (∫ τ in Ioo a_vert b_vert, f1 τ) / (3 * R / 2)
        have hnn : 0 ≤ ∫ τ in Ioo a_vert b_vert, (f1 τ - avg1) ^ 2 := integral_nonneg fun _ => sq_nonneg _
        have hexp : (fun τ => (f1 τ - avg1) ^ 2) = fun τ => (f1 τ) ^ 2 - (2 * avg1) * f1 τ + avg1 ^ 2 := by
          ext τ; ring
        rw [hexp] at hnn
        have h12 : Integrable (fun τ => (f1 τ) ^ 2 - (2 * avg1) * f1 τ) (volume.restrict (Ioo a_vert b_vert)) :=
          hf1_sq_int.sub (hf1_int.const_mul _)
        rw [integral_add h12 (integrable_const _), integral_sub hf1_sq_int (hf1_int.const_mul _),
          integral_const_mul] at hnn
        simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, hvol] at hnn
        have havg_eq : (3 * R / 2) * avg1 = ∫ τ in Ioo a_vert b_vert, f1 τ := by
          dsimp [avg1]; field_simp [hR_pos.ne']
        simp_rw [← hf1_sq]
        rw [← havg_eq] at hnn ⊢
        nlinarith [hR_pos]
      have hsq_le : (u x - u (updateCoord x k0 t)) ^ 2 ≤
          (3 * R / 2) * ∫ τ in Ioo a_vert b_vert, Gvert (updateCoord x k0 τ) := by
        have h1 : (u x - u (updateCoord x k0 t)) ^ 2 ≤
            (∫ τ in Ioo a_vert b_vert,
              (U ∩ Ω).indicator (fun p => |coordinateDerivative k0 u p|) (updateCoord x k0 τ)) ^ 2 := by
          rw [← sq_abs]
          have hnn_int : 0 ≤ ∫ τ in Ioo a_vert b_vert,
              (U ∩ Ω).indicator (fun p => |coordinateDerivative k0 u p|) (updateCoord x k0 τ) :=
            integral_nonneg fun τ => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _
          exact sq_le_sq' (by linarith [abs_nonneg (u x - u (updateCoord x k0 t))]) habs_le
        exact h1.trans hcs1d
      linarith
    have hbot_int : IntegrableOn (fun t => (u (updateCoord x k0 t) - mB) ^ 2) (Ioo a_bot b_bot) volume :=
      ((((hu_cont.comp hcont_line).sub continuous_const).pow 2).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    have : IsFiniteMeasure (volume.restrict (Ioo a_bot b_bot)) :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioo]; exact ENNReal.ofReal_lt_top⟩
    have hvol_bot : (volume (Ioo a_bot b_bot)).toReal = R / 2 := by
      rw [Real.volume_Ioo, hlen_bot, ENNReal.toReal_ofReal (by positivity)]
    set c1 : ℝ := 2 * (3 * R / 2) * ∫ τ in Ioo a_vert b_vert, Gvert (updateCoord x k0 τ)
    have hbot_rhs_int : Integrable (fun t => c1 + 2 * (u (updateCoord x k0 t) - mB) ^ 2)
        (volume.restrict (Ioo a_bot b_bot)) :=
      (integrable_const c1).add (hbot_int.const_mul 2)
    have hmono := setIntegral_mono_on (integrable_const ((u x - mB) ^ 2)) hbot_rhs_int
      measurableSet_Ioo hfor_t
    rw [integral_add (integrable_const c1) (hbot_int.const_mul 2), integral_const c1,
      integral_const_mul 2] at hmono
    simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, hvol_bot] at hmono
    have hmul : (R / 2) * (u x - mB) ^ 2 ≤
        (R / 2) * (c1 + (4 / R) * ∫ t in Ioo a_bot b_bot, (u (updateCoord x k0 t) - mB) ^ 2) := by
      have hcalc : (R / 2) * ((4 / R) * ∫ t in Ioo a_bot b_bot, (u (updateCoord x k0 t) - mB) ^ 2) =
          2 * ∫ t in Ioo a_bot b_bot, (u (updateCoord x k0 t) - mB) ^ 2 := by
        field_simp [hR_pos.ne']; ring
      rw [mul_add, hcalc]
      exact hmono
    exact le_of_mul_le_mul_left hmul (by positivity)
  have hGvert_int_U : IntegrableOn Gvert U volume := by
    have hdom : IntegrableOn (fun p => (coordinateDerivative k0 u p) ^ 2) U volume :=
      (((hdu_cont k0).pow 2).continuousOn.integrableOn_compact hcomp_U).mono_set subset_closure
    have hmeas : AEStronglyMeasurable Gvert (volume.restrict U) :=
      (((hdu_cont k0).pow 2).measurable.indicator hUΩ_open.measurableSet).aestronglyMeasurable
    refine hdom.mono' hmeas (Filter.Eventually.of_forall fun p => ?_)
    dsimp [Gvert]
    by_cases hmem : p ∈ U ∩ Ω
    · simp [Set.indicator_of_mem hmem]
    · simp [Set.indicator_of_notMem hmem, sq_nonneg]
  have hcomp_Bint : IsCompact (closure B_int) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (isBounded_boxSet aB bB).closure
  have hu_mB_int_B : IntegrableOn (fun q => (u q - mB) ^ 2) B_int volume :=
    (((hu_cont.sub continuous_const).pow 2).continuousOn.integrableOn_compact hcomp_Bint).mono_set subset_closure
  have hupd_cont : Continuous (fun q : Space (n + 1) × ℝ => updateCoord q.1 k0 q.2) := by
    have heq : (fun q : Space (n + 1) × ℝ => updateCoord q.1 k0 q.2) =
        fun q => q.1 + (q.2 - q.1 k0) • EuclideanSpace.single k0 (1 : ℝ) :=
      funext fun q => updateCoord_eq_add q.1 k0 q.2
    rw [heq]
    exact continuous_fst.add
      ((continuous_snd.sub ((EuclideanSpace.proj k0).continuous.comp continuous_fst)).smul continuous_const)
  have hT1_int_U : IntegrableOn (fun x => ∫ τ in Ioo a_vert b_vert, Gvert (updateCoord x k0 τ)) U volume := by
    have hdom : Integrable (fun q : Space (n + 1) × ℝ => (coordinateDerivative k0 u (updateCoord q.1 k0 q.2)) ^ 2)
        ((volume.restrict U).prod (volume.restrict (Ioo a_vert b_vert))) := by
      rw [Measure.prod_restrict]
      exact ((((hdu_cont k0).comp hupd_cont).pow 2).continuousOn.integrableOn_compact
        (hcomp_U.prod isCompact_Icc)).mono_set (Set.prod_mono subset_closure Ioo_subset_Icc_self)
    have hmeas : AEStronglyMeasurable (fun q : Space (n + 1) × ℝ => Gvert (updateCoord q.1 k0 q.2))
        ((volume.restrict U).prod (volume.restrict (Ioo a_vert b_vert))) :=
      ((((hdu_cont k0).pow 2).measurable.indicator hUΩ_open.measurableSet).comp hupd_cont.measurable).aestronglyMeasurable
    have hprod : Integrable (fun q : Space (n + 1) × ℝ => Gvert (updateCoord q.1 k0 q.2))
        ((volume.restrict U).prod (volume.restrict (Ioo a_vert b_vert))) :=
      hdom.mono' hmeas (Filter.Eventually.of_forall fun q => by
        dsimp [Gvert]
        by_cases hmem : updateCoord q.1 k0 q.2 ∈ U ∩ Ω
        · simp [Set.indicator_of_mem hmem]
        · simp [Set.indicator_of_notMem hmem, sq_nonneg])
    exact hprod.integral_prod_left
  have hT2_int_U : IntegrableOn (fun x => ∫ t in Ioo a_bot b_bot, (u (updateCoord x k0 t) - mB) ^ 2) U volume := by
    have hprod : Integrable (fun q : Space (n + 1) × ℝ => (u (updateCoord q.1 k0 q.2) - mB) ^ 2)
        ((volume.restrict U).prod (volume.restrict (Ioo a_bot b_bot))) := by
      rw [Measure.prod_restrict]
      exact ((((hu_cont.comp hupd_cont).sub continuous_const).pow 2).continuousOn.integrableOn_compact
        (hcomp_U.prod isCompact_Icc)).mono_set (Set.prod_mono subset_closure Ioo_subset_Icc_self)
    exact hprod.integral_prod_left
  have hu_mB_int_UΩ : IntegrableOn (fun x => (u x - mB) ^ 2) (U ∩ Ω) volume :=
    (hu_UΩ_memLp.sub (memLp_const mB)).integrable_sq
  have hstep1 : (∫ x in U ∩ Ω, (u x - mB) ^ 2) ≤
      2 * (3 * R / 2) * (∫ x in U, ∫ τ in Ioo a_vert b_vert, Gvert (updateCoord x k0 τ)) +
      (4 / R) * ∫ x in U, ∫ t in Ioo a_bot b_bot, (u (updateCoord x k0 t) - mB) ^ 2 := by
    have hsum_int : Integrable (fun x =>
        2 * (3 * R / 2) * (∫ τ in Ioo a_vert b_vert, Gvert (updateCoord x k0 τ)) +
        (4 / R) * (∫ t in Ioo a_bot b_bot, (u (updateCoord x k0 t) - mB) ^ 2))
        (volume.restrict (U ∩ Ω)) :=
      ((hT1_int_U.mono_set Set.inter_subset_left).const_mul (2 * (3 * R / 2))).add
        ((hT2_int_U.mono_set Set.inter_subset_left).const_mul (4 / R))
    have hmono1 := setIntegral_mono_on hu_mB_int_UΩ hsum_int hUΩ_open.measurableSet hpt_u
    rw [integral_add ((hT1_int_U.mono_set Set.inter_subset_left).const_mul _)
      ((hT2_int_U.mono_set Set.inter_subset_left).const_mul _),
      integral_const_mul, integral_const_mul] at hmono1
    have hset1 : (∫ x in U ∩ Ω, ∫ τ in Ioo a_vert b_vert, Gvert (updateCoord x k0 τ)) ≤
        ∫ x in U, ∫ τ in Ioo a_vert b_vert, Gvert (updateCoord x k0 τ) :=
      setIntegral_mono_set hT1_int_U
        (Filter.Eventually.of_forall fun x => integral_nonneg fun τ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
        (Filter.Eventually.of_forall Set.inter_subset_left)
    have hset2 : (∫ x in U ∩ Ω, ∫ t in Ioo a_bot b_bot, (u (updateCoord x k0 t) - mB) ^ 2) ≤
        ∫ x in U, ∫ t in Ioo a_bot b_bot, (u (updateCoord x k0 t) - mB) ^ 2 :=
      setIntegral_mono_set hT2_int_U
        (Filter.Eventually.of_forall fun x => integral_nonneg fun _ => sq_nonneg _)
        (Filter.Eventually.of_forall Set.inter_subset_left)
    have hmul2 : (4 / R) * (∫ x in U ∩ Ω, ∫ t in Ioo a_bot b_bot, (u (updateCoord x k0 t) - mB) ^ 2) ≤
        (4 / R) * (∫ x in U, ∫ t in Ioo a_bot b_bot, (u (updateCoord x k0 t) - mB) ^ 2) :=
      mul_le_mul_of_nonneg_left hset2 (by positivity)
    nlinarith [hR_pos, hmono1, hset1, hmul2]
  have hFub1 : (∫ x in U, ∫ τ in Ioo a_vert b_vert, Gvert (updateCoord x k0 τ)) =
      (3 * R / 2) * ∫ q in U ∩ Ω, (coordinateDerivative k0 u q) ^ 2 := by
    have hupd_a : Function.update aU k0 a_vert = aU := by rw [← haU_k0, Function.update_eq_self]
    have hupd_b : Function.update bU k0 b_vert = bU := by rw [← hbU_k0, Function.update_eq_self]
    have h := box_integral_update_coord k0 aU bU habU a_vert b_vert hab_vert Gvert
      (by rwa [hupd_a, hupd_b])
    rw [hupd_a, hupd_b, haU_k0, hbU_k0, hlen_vert] at h
    rw [h]
    congr 1
    dsimp [Gvert]
    rw [setIntegral_indicator hUΩ_open.measurableSet]
    have hinter : U ∩ (U ∩ Ω) = U ∩ Ω := by ext x; simp
    rw [hinter]
  have hFub2 : (∫ x in U, ∫ t in Ioo a_bot b_bot, (u (updateCoord x k0 t) - mB) ^ 2) =
      (3 * R / 2) * ∫ q in B_int, (u q - mB) ^ 2 := by
    have h := box_integral_update_coord k0 aU bU habU a_bot b_bot hab_bot
      (fun q => (u q - mB) ^ 2) hu_mB_int_B
    rw [haU_k0, hbU_k0, hlen_vert] at h
    exact h
  have hterm1_le : (∫ q in U ∩ Ω, (coordinateDerivative k0 u q) ^ 2) ≤ E := hgrad_le k0
  have hterm2_le : (∫ q in B_int, (u q - mB) ^ 2) ≤ C_B * E := by
    have hsm := box_poincare_smooth aB bB habB hu_diff hu_cont hdu_cont
    have hB_grad : ∀ j : Fin (n + 1), (∫ q in B_int, (coordinateDerivative j u q) ^ 2) ≤ E := fun j => by
      have hdom_j : IntegrableOn (fun q => (coordinateDerivative j u q) ^ 2) (U ∩ Ω) volume :=
        (((hdu_cont j).pow 2).continuousOn.integrableOn_compact hcomp_U).mono_set
          (Set.inter_subset_left.trans subset_closure)
      have hsub_le : (∫ q in B_int, (coordinateDerivative j u q) ^ 2) ≤
          ∫ q in U ∩ Ω, (coordinateDerivative j u q) ^ 2 :=
        setIntegral_mono_set hdom_j (Filter.Eventually.of_forall fun _ => sq_nonneg _)
          (Filter.Eventually.of_forall (Set.subset_inter hB_sub_U hB_sub_Ω))
      exact hsub_le.trans (hgrad_le j)
    calc
      (∫ q in B_int, (u q - mB) ^ 2)
          ≤ (((n + 1 : ℕ) : ℝ) / 2) * ∑ j : Fin (n + 1), (bB j - aB j) ^ 2 *
            ∫ q in B_int, (coordinateDerivative j u q) ^ 2 := hsm
      _ ≤ (((n + 1 : ℕ) : ℝ) / 2) * ∑ j : Fin (n + 1), (bB j - aB j) ^ 2 * E :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hB_grad j) (sq_nonneg _)) (by positivity)
      _ = C_B * E := by rw [← Finset.sum_mul]; ring
  have h4R : (4 / R) * (3 * R / 2) = 6 := by field_simp [hR_pos.ne']; ring
  rw [hFub1, hFub2] at hstep1
  have hcomb : 2 * (3 * R / 2) * ((3 * R / 2) * ∫ q in U ∩ Ω, (coordinateDerivative k0 u q) ^ 2) +
      (4 / R) * ((3 * R / 2) * ∫ q in B_int, (u q - mB) ^ 2) ≤ (2 * (3 * R / 2) ^ 2 + 6 * C_B) * E := by
    have h1 : (4 / R) * ((3 * R / 2) * ∫ q in B_int, (u q - mB) ^ 2) =
        6 * ∫ q in B_int, (u q - mB) ^ 2 := by
      rw [← mul_assoc, h4R]
    rw [h1]
    nlinarith [hterm1_le, hterm2_le, hR_pos]
  exact hvar_mB.trans (hstep1.trans hcomb)

private lemma boundary_poincare {n : ℕ} {Ω : Set (Space (n + 1))}
    (hΩ : IsC31Domain Ω) {x0 : Space (n + 1)} (hx0 : x0 ∈ frontier Ω) :
    ∃ U : Set (Space (n + 1)), IsOpen U ∧ x0 ∈ U ∧ (U ∩ Ω).Nonempty ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Space (n + 1) → ℝ) (Dw : Space (n + 1) → Fin (n + 1) → ℝ),
        MemLp w 2 (volume.restrict Ω) →
        (∀ j : Fin (n + 1), MemLp (fun x => Dw x j) 2 (volume.restrict Ω) ∧
          IsWeakPartial Ω j w (fun x => Dw x j)) →
        (∫ x in U ∩ Ω, (w x - setAvg (U ∩ Ω) w) ^ 2) ≤
          C * ∫ x in Ω, ∑ j : Fin (n + 1), (Dw x j) ^ 2 := by
  have ⟨hopen, _hconn, hbdd, _⟩ := hΩ
  obtain ⟨k0, s, R, a_vert, b_vert, a_bot, b_bot, ε_cone, aU, bU,
    hs_abs, hR_pos, hab_vert, hlen_vert, hab_bot, hlen_bot, hbot_sub_vert,
    hεc_pos, hεc_half, habU, haU_k0, hbU_k0, hx0_U, hB_sub_Ω, hver_seg, hcone⟩ :=
    boundary_box_geometry hΩ hx0
  let aB : Fin (n + 1) → ℝ := Function.update aU k0 a_bot
  let bB : Fin (n + 1) → ℝ := Function.update bU k0 b_bot
  have habB : ∀ j : Fin (n + 1), aB j < bB j := fun j => by
    by_cases hjk : j = k0
    · rw [hjk]; simp [aB, bB, hab_bot]
    · simp [aB, bB, hjk, habU j]
  let U : Set (Space (n + 1)) := boxSet aU bU
  let B_int : Set (Space (n + 1)) := boxSet aB bB
  have hU_open : IsOpen U := isOpen_boxSet aU bU
  have hB_sub_U : B_int ⊆ U := by
    intro y hy j
    by_cases hjk : j = k0
    · rw [hjk]
      have := hy k0
      simp only [aB, bB, Function.update_self] at this
      rw [haU_k0, hbU_k0]
      exact hbot_sub_vert this
    · have := hy j
      simpa [aB, bB, Function.update, hjk] using this
  have hUΩ_ne : (U ∩ Ω).Nonempty := (boxSet_nonempty habB).mono (Set.subset_inter hB_sub_U hB_sub_Ω)
  set C_B : ℝ := (((n + 1 : ℕ) : ℝ) / 2) * ∑ j : Fin (n + 1), (bB j - aB j) ^ 2
  set C_total : ℝ := 2 * (3 * R / 2) ^ 2 + 6 * C_B
  have hC_nn : 0 ≤ C_total := by
    have : 0 ≤ C_B := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    positivity
  refine ⟨U, hU_open, hx0_U, hUΩ_ne, C_total, hC_nn, fun w Dw hw hDw => ?_⟩
  have hUΩ_open : IsOpen (U ∩ Ω) := hU_open.inter hopen
  have hUΩ_sub : U ∩ Ω ⊆ Ω := Set.inter_subset_right
  have hUΩ_fin : volume (U ∩ Ω) < ⊤ := (hbdd.subset hUΩ_sub).measure_lt_top
  have hw_UΩ : MemLp w 2 (volume.restrict (U ∩ Ω)) :=
    hw.mono_measure (Measure.restrict_mono hUΩ_sub le_rfl)
  set E : ℝ := ∫ x in Ω, ∑ j : Fin (n + 1), (Dw x j) ^ 2
  have hE_nn : 0 ≤ E := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE_eq : E = ∑ j : Fin (n + 1), ∫ x in Ω, (Dw x j) ^ 2 :=
    integral_finsetSum _ fun j _ => (hDw j).1.integrable_sq
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set S_bound : ℝ := Real.sqrt (C_total * E)
  set η : ℝ := min (ε / 2) ((ε / (4 * (S_bound + 1))) ^ 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have htend := tendsto_l2_translate ((memLp_indicator_iff_restrict hopen.measurableSet).mpr hw)
  rw [Metric.tendsto_nhds] at htend
  obtain ⟨δ_tr, hδ_tr_pos, hδ_tr⟩ := Metric.eventually_nhds_iff.mp (htend η hη_pos)
  set δ : ℝ := min (R / 2) (δ_tr / 4)
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ_le : δ ≤ R / 2 := min_le_left _ _
  set v0 : Space (n + 1) := (-s * δ) • EuclideanSpace.single k0 (1 : ℝ)
  set r_m : ℝ := ε_cone * δ
  have hrm_pos : 0 < r_m := by positivity
  let u : Space (n + 1) → ℝ := shiftedMoll Ω v0 r_m hrm_pos w
  have hu_diff : ∀ x : Space (n + 1), HasFDerivAt u (fderiv ℝ u x) x := fun x =>
    (shiftedMoll_hasFDerivAt hbdd v0 r_m hrm_pos hw x).differentiableAt.hasFDerivAt
  have hu_cont : Continuous u :=
    continuous_iff_continuousAt.mpr fun x => (hu_diff x).continuousAt
  have hdu_cont : ∀ j : Fin (n + 1), Continuous (coordinateDerivative j u) := fun j =>
    shiftedMoll_coordDeriv_continuous hbdd v0 r_m hrm_pos hw j
  have hdu_eq_UΩ : ∀ (j : Fin (n + 1)) (x : Space (n + 1)), x ∈ U ∩ Ω →
      coordinateDerivative j u x = shiftedMoll Ω v0 r_m hrm_pos (fun y => Dw y j) x := fun j x hx =>
    shiftedMoll_coordDeriv_eq hopen hbdd v0 r_m hrm_pos hw (hDw j).2 (hcone δ hδ_pos hδ_le x hx)
  have hcomp_U : IsCompact (closure U) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure (isBounded_boxSet aU bU).closure
  have hu_UΩ_memLp : MemLp u 2 (volume.restrict (U ∩ Ω)) := by
    obtain ⟨Mu, hMu⟩ := hcomp_U.exists_bound_of_continuousOn hu_cont.continuousOn
    have : IsFiniteMeasure (volume.restrict (U ∩ Ω)) := ⟨by rw [Measure.restrict_apply_univ]; exact hUΩ_fin⟩
    exact MemLp.of_bound hu_cont.aestronglyMeasurable Mu
      ((ae_restrict_iff' hUΩ_open.measurableSet).mpr (Filter.Eventually.of_forall fun x hx =>
        hMu x (subset_closure hx.1)))
  have hgrad_le_E : ∀ j : Fin (n + 1), (∫ q in U ∩ Ω, (coordinateDerivative j u q) ^ 2) ≤ E := by
    intro j
    have heq : (∫ q in U ∩ Ω, (coordinateDerivative j u q) ^ 2) =
        ∫ q in U ∩ Ω, (shiftedMoll Ω v0 r_m hrm_pos (fun y => Dw y j) q) ^ 2 :=
      setIntegral_congr_fun hUΩ_open.measurableSet fun q hq => by rw [hdu_eq_UΩ j q hq]
    rw [heq, hE_eq]
    exact (shiftedMoll_l2_le hopen hbdd v0 r_m hrm_pos (hDw j).1).trans
      (Finset.single_le_sum (f := fun i => ∫ y in Ω, (Dw y i) ^ 2)
        (fun i _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ j))
  have hu_bound : (∫ x in U ∩ Ω, (u x - setAvg (U ∩ Ω) u) ^ 2) ≤ C_total * E :=
    boundary_poincare_smooth hopen hbdd k0 R a_vert b_vert a_bot b_bot aU bU
      hR_pos hab_vert hlen_vert hab_bot hlen_bot hbot_sub_vert habU haU_k0 hbU_k0
      hB_sub_Ω hver_seg hu_diff hu_cont hdu_cont hgrad_le_E
  -- Approximation error ∫_{U ∩ Ω} (w - u)^2 ≤ η
  have hdiff_le : (∫ x in U ∩ Ω, (w x - u x) ^ 2) ≤ η := by
    have hsym : (∫ x in U ∩ Ω, (w x - u x) ^ 2) = ∫ x in U ∩ Ω, (u x - w x) ^ 2 :=
      integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring)
    rw [hsym]
    refine shiftedMoll_l2_sub_le hopen hbdd hUΩ_sub hUΩ_open.measurableSet v0 r_m hrm_pos hw fun z hz => ?_
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hv0_norm : ‖v0‖ = δ := by
      dsimp [v0]
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, hs_abs, abs_of_pos hδ_pos]
      simp
    have hz_norm : ‖z‖ < δ_tr := by
      calc ‖z‖ = ‖(z - v0) + v0‖ := by abel_nf
        _ ≤ ‖z - v0‖ + ‖v0‖ := norm_add_le _ _
        _ ≤ ε_cone * δ + δ := by linarith [hz, hv0_norm]
        _ ≤ (1 / 2) * δ + δ := by nlinarith [hεc_half, hδ_pos]
        _ < δ_tr := by linarith [min_le_right (R / 2) (δ_tr / 4)]
    have hlt := hδ_tr (by simpa [dist_zero_right] using hz_norm)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hlt
    exact hlt.le
  have hvar := variance_approx_bound hUΩ_fin hw_UΩ hu_UΩ_memLp
  have hsq1 : Real.sqrt (∫ x in U ∩ Ω, (w x - u x) ^ 2) ≤ Real.sqrt η := Real.sqrt_le_sqrt hdiff_le
  have hsq2 : Real.sqrt (∫ x in U ∩ Ω, (u x - setAvg (U ∩ Ω) u) ^ 2) ≤ S_bound := Real.sqrt_le_sqrt hu_bound
  have hη1 : η ≤ ε / 2 := min_le_left _ _
  have hη2 : Real.sqrt η ≤ ε / (4 * (S_bound + 1)) := by
    have h := Real.sqrt_le_sqrt (min_le_right (ε / 2) ((ε / (4 * (S_bound + 1))) ^ 2))
    rwa [Real.sqrt_sq (by positivity)] at h
  have hcross : 2 * Real.sqrt (∫ x in U ∩ Ω, (w x - u x) ^ 2) *
      Real.sqrt (∫ x in U ∩ Ω, (u x - setAvg (U ∩ Ω) u) ^ 2) ≤ ε / 2 := by
    calc
      2 * Real.sqrt (∫ x in U ∩ Ω, (w x - u x) ^ 2) *
          Real.sqrt (∫ x in U ∩ Ω, (u x - setAvg (U ∩ Ω) u) ^ 2)
          ≤ 2 * Real.sqrt η * S_bound := by
            have := mul_le_mul hsq1 hsq2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
            linarith
      _ ≤ 2 * (ε / (4 * (S_bound + 1))) * S_bound := by
            have := mul_le_mul_of_nonneg_right hη2 (Real.sqrt_nonneg (C_total * E))
            linarith
      _ ≤ ε / 2 := by
            have hSnn : 0 ≤ S_bound := Real.sqrt_nonneg _
            have hpos : 0 < 4 * (S_bound + 1) := by positivity
            rw [show 2 * (ε / (4 * (S_bound + 1))) * S_bound = (2 * S_bound * ε) / (4 * (S_bound + 1)) by ring,
              div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
            nlinarith
  linarith [hvar, hu_bound, hdiff_le, hη1, hcross]

-- Section P6: Finite open-cover gluing via connectedness and final C3.1 Poincare theorem

private lemma setIntegral_biUnion_finset_le {d : ℕ} {ι : Type*} (s : Finset ι)
    (V : ι → Set (Space d)) (hV_meas : ∀ a ∈ s, MeasurableSet (V a))
    {Ω : Set (Space d)} (hV_sub : ∀ a ∈ s, V a ⊆ Ω)
    {f : Space d → ℝ} (hf_nn : ∀ x, 0 ≤ f x) (hf_int : IntegrableOn f Ω volume) :
    (∫ x in ⋃ a ∈ s, V a, f x) ≤ ∑ a ∈ s, ∫ x in V a, f x := by
  have hU_meas : MeasurableSet (⋃ a ∈ s, V a) :=
    Finset.measurableSet_biUnion s hV_meas
  have hU_sub : (⋃ a ∈ s, V a) ⊆ Ω := Set.iUnion₂_subset hV_sub
  rw [← integral_indicator hU_meas]
  have hrhs : ∑ a ∈ s, ∫ x in V a, f x = ∫ x : Space d, ∑ a ∈ s, (V a).indicator f x := by
    rw [integral_finsetSum _ fun a ha =>
      (hf_int.mono_set (hV_sub a ha)).integrable_indicator (hV_meas a ha)]
    refine Finset.sum_congr rfl fun a ha => (integral_indicator (hV_meas a ha)).symm
  rw [hrhs]
  refine integral_mono ((hf_int.mono_set hU_sub).integrable_indicator hU_meas)
    (integrable_finsetSum _ fun a ha =>
      (hf_int.mono_set (hV_sub a ha)).integrable_indicator (hV_meas a ha)) fun x => ?_
  by_cases hx : x ∈ ⋃ a ∈ s, V a
  · rw [Set.indicator_of_mem hx]
    simp only [Set.mem_iUnion, exists_prop] at hx
    obtain ⟨a0, ha0, hx0⟩ := hx
    have hsingle : (V a0).indicator f x ≤ ∑ a ∈ s, (V a).indicator f x :=
      Finset.single_le_sum (f := fun a => (V a).indicator f x)
        (fun a _ => Set.indicator_nonneg (fun _ _ => hf_nn _) _) ha0
    rwa [Set.indicator_of_mem hx0] at hsingle
  · rw [Set.indicator_of_notMem hx]
    exact Finset.sum_nonneg fun a _ => Set.indicator_nonneg (fun _ _ => hf_nn _) _

private lemma poincare_on_c31 {d : ℕ} {Ω : Set (Space d)} (hΩ : IsC31Domain Ω) :
    ∃ C_P : ℝ, 0 ≤ C_P ∧
      ∀ (v : Field d) (Dv : Gradient d),
        IsH1WithGradient Ω v Dv → HasZeroDivergenceAndNormalTrace Ω v →
        (∫ x in Ω, ∑ i : Fin d, (v x i) ^ 2) ≤
          C_P * ∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (Dv x i j) ^ 2 := by
  cases d with
  | zero =>
    refine ⟨0, le_rfl, fun v Dv _ _ => by simp⟩
  | succ n =>
    have ⟨hopen, hconn, hbdd, _ρ, _hρ3, _hΩ_eq, _hfr⟩ := hΩ
    -- Step 1: Local Poincare neighborhood at every point x ∈ closure Ω
    have hlocal : ∀ x : closure Ω,
        ∃ U : Set (Space (n + 1)), IsOpen U ∧ (x : Space (n + 1)) ∈ U ∧ (U ∩ Ω).Nonempty ∧
          ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Space (n + 1) → ℝ) (Dw : Space (n + 1) → Fin (n + 1) → ℝ),
            MemLp w 2 (volume.restrict Ω) →
            (∀ j : Fin (n + 1), MemLp (fun y => Dw y j) 2 (volume.restrict Ω) ∧
              IsWeakPartial Ω j w (fun y => Dw y j)) →
            (∫ y in U ∩ Ω, (w y - setAvg (U ∩ Ω) w) ^ 2) ≤
              C * ∫ y in Ω, ∑ j : Fin (n + 1), (Dw y j) ^ 2 := by
      intro ⟨x, hx_cl⟩
      by_cases hxΩ : x ∈ Ω
      · obtain ⟨ρ0, hρ0_pos, hball⟩ := Metric.isOpen_iff.mp hopen x hxΩ
        set r : ℝ := ρ0 / (2 * ((n + 1 : ℕ) : ℝ) + 1)
        have hr_pos : 0 < r := by positivity
        let a : Fin (n + 1) → ℝ := fun j => x j - r
        let b : Fin (n + 1) → ℝ := fun j => x j + r
        have hab : ∀ j, a j < b j := fun j => by dsimp [a, b]; linarith
        have hcl_sub : closure (boxSet a b) ⊆ Ω := by
          have hclosed_box : IsClosed {y : Space (n + 1) | ∀ j : Fin (n + 1), |y j - x j| ≤ r} := by
            have heq : {y : Space (n + 1) | ∀ j : Fin (n + 1), |y j - x j| ≤ r} =
                ⋂ j : Fin (n + 1), {y : Space (n + 1) | |y j - x j| ≤ r} := by ext y; simp
            rw [heq]
            exact isClosed_iInter fun j =>
              isClosed_le (((EuclideanSpace.proj j).continuous.sub continuous_const).abs) continuous_const
          have hsub_cl : closure (boxSet a b) ⊆ {y : Space (n + 1) | ∀ j : Fin (n + 1), |y j - x j| ≤ r} :=
            closure_minimal (fun y hy j => by
              obtain ⟨h1, h2⟩ := hy j
              dsimp [a, b] at h1 h2
              rw [abs_le]; constructor <;> linarith) hclosed_box
          intro y hy
          have hyc := hsub_cl hy
          apply hball
          rw [Metric.mem_ball, dist_eq_norm, EuclideanSpace.norm_eq]
          have hsum_nn : 0 ≤ ∑ j : Fin (n + 1), |y j - x j| := Finset.sum_nonneg fun _ _ => abs_nonneg _
          have hnorm_le : Real.sqrt (∑ j : Fin (n + 1), ‖(y - x) j‖ ^ 2) ≤ ∑ j : Fin (n + 1), |y j - x j| := by
            rw [← Real.sqrt_sq hsum_nn]
            apply Real.sqrt_le_sqrt
            have hsq : ∀ (s0 : Finset (Fin (n + 1))) (f : Fin (n + 1) → ℝ), (∀ j ∈ s0, 0 ≤ f j) →
                ∑ j ∈ s0, (f j) ^ 2 ≤ (∑ j ∈ s0, f j) ^ 2 := by
              intro s0 f hf
              induction s0 using Finset.cons_induction with
              | empty => simp
              | cons k s' hk ih =>
                rw [Finset.sum_cons, Finset.sum_cons]
                have hk0' : 0 ≤ f k := hf k (Finset.mem_cons_self _ _)
                have hs0' : 0 ≤ ∑ j ∈ s', f j := Finset.sum_nonneg fun j hj => hf j (Finset.mem_cons_of_mem hj)
                nlinarith [ih fun j hj => hf j (Finset.mem_cons_of_mem hj)]
            have h1' : ∀ j : Fin (n + 1), ‖(y - x) j‖ ^ 2 = |y j - x j| ^ 2 := fun j => by
              rw [Real.norm_eq_abs]; rfl
            simp_rw [h1']
            exact hsq Finset.univ (fun j => |y j - x j|) fun _ _ => abs_nonneg _
          have hsum_le : ∑ j : Fin (n + 1), |y j - x j| ≤ ((n + 1 : ℕ) : ℝ) * r := by
            calc ∑ j : Fin (n + 1), |y j - x j|
                ≤ ∑ _j : Fin (n + 1), r := Finset.sum_le_sum fun j _ => hyc j
              _ = ((n + 1 : ℕ) : ℝ) * r := by simp
          have hlt : ((n + 1 : ℕ) : ℝ) * r < ρ0 := by
            dsimp [r]
            have hden : (0 : ℝ) < 2 * ((n + 1 : ℕ) : ℝ) + 1 := by positivity
            rw [show ((n + 1 : ℕ) : ℝ) * (ρ0 / (2 * ((n + 1 : ℕ) : ℝ) + 1)) =
              (((n + 1 : ℕ) : ℝ) * ρ0) / (2 * ((n + 1 : ℕ) : ℝ) + 1) by ring,
              div_lt_iff₀ hden]
            nlinarith
          linarith
        obtain ⟨C, hC_nn, hC⟩ := box_poincare hopen hbdd a b hab hcl_sub
        have hB_sub : boxSet a b ⊆ Ω := subset_closure.trans hcl_sub
        have hinter : boxSet a b ∩ Ω = boxSet a b := Set.inter_eq_left.mpr hB_sub
        refine ⟨boxSet a b, isOpen_boxSet a b, fun j => by dsimp [a, b]; constructor <;> linarith,
          by rw [hinter]; exact boxSet_nonempty hab, C, hC_nn, fun w Dw hw hDw => ?_⟩
        rw [hinter]
        exact hC w Dw hw hDw
      · have hx_fr : x ∈ frontier Ω := by
          rw [frontier, hopen.interior_eq]
          exact ⟨hx_cl, hxΩ⟩
        exact boundary_poincare hΩ hx_fr
    choose U_of hU_open hU_mem hU_ne C_of hC_nn hC_poinc using hlocal
    -- Step 2: Finite subcover of compact closure Ω
    have hcomp : IsCompact (closure Ω) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
    have hcov_all : closure Ω ⊆ ⋃ x : closure Ω, U_of x := fun y hy =>
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hU_mem ⟨y, hy⟩⟩
    obtain ⟨s, hs_cov⟩ := hcomp.elim_finite_subcover U_of hU_open hcov_all
    let V : closure Ω → Set (Space (n + 1)) := fun a => U_of a ∩ Ω
    have hV_open : ∀ a, IsOpen (V a) := fun a => (hU_open a).inter hopen
    have hV_sub : ∀ a, V a ⊆ Ω := fun a => Set.inter_subset_right
    have hΩ_eq_U : Ω = ⋃ a ∈ s, V a := by
      ext y
      constructor
      · intro hy
        have hy_cov := hs_cov (subset_closure hy)
        simp only [Set.mem_iUnion, exists_prop] at hy_cov ⊢
        obtain ⟨a, ha, hyU⟩ := hy_cov
        exact ⟨a, ha, hyU, hy⟩
      · intro hy
        simp only [Set.mem_iUnion, exists_prop] at hy
        obtain ⟨a, _, _, hyΩ⟩ := hy
        exact hyΩ
    have hs_ne : s.Nonempty := by
      obtain ⟨y, hy⟩ := hconn.nonempty
      rw [hΩ_eq_U] at hy
      simp only [Set.mem_iUnion, exists_prop] at hy
      obtain ⟨a, ha, _⟩ := hy
      exact ⟨a, ha⟩
    obtain ⟨a0, ha0_s⟩ := hs_ne
    -- Step 3: Connectedness of overlap graph on s
    let Adj : closure Ω → closure Ω → Prop := fun a b => a ∈ s ∧ b ∈ s ∧ (V a ∩ V b).Nonempty
    let Reach : closure Ω → Prop := Relation.ReflTransGen Adj a0
    have hall_reach : ∀ a ∈ s, Reach a := by
      let W1 : Set (Space (n + 1)) := ⋃ a ∈ s, ⋃ (_ : Reach a), V a
      let W2 : Set (Space (n + 1)) := ⋃ a ∈ s, ⋃ (_ : ¬ Reach a), V a
      have hW1_open : IsOpen W1 := isOpen_biUnion fun a _ => isOpen_iUnion fun _ => hV_open a
      have hW2_open : IsOpen W2 := isOpen_biUnion fun a _ => isOpen_iUnion fun _ => hV_open a
      have hcov_W : Ω ⊆ W1 ∪ W2 := by
        intro y hy
        rw [hΩ_eq_U] at hy
        simp only [Set.mem_iUnion, exists_prop] at hy
        obtain ⟨a, ha, hyV⟩ := hy
        by_cases hr : Reach a
        · exact Or.inl (Set.mem_biUnion ha (Set.mem_iUnion.mpr ⟨hr, hyV⟩))
        · exact Or.inr (Set.mem_biUnion ha (Set.mem_iUnion.mpr ⟨hr, hyV⟩))
      have hW1_ne : (Ω ∩ W1).Nonempty := by
        obtain ⟨y, hyV⟩ := hU_ne a0
        exact ⟨y, hyV.2, Set.mem_biUnion ha0_s (Set.mem_iUnion.mpr ⟨Relation.ReflTransGen.refl, hyV⟩)⟩
      have hdisj : W1 ∩ W2 = ∅ := by
        ext y
        simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
        intro hy1 hy2
        simp only [W1, W2, Set.mem_iUnion, exists_prop] at hy1 hy2
        obtain ⟨a, ha, hra, hya⟩ := hy1
        obtain ⟨b, hb, hnb, hyb⟩ := hy2
        exact hnb (Relation.ReflTransGen.tail hra ⟨ha, hb, ⟨y, hya, hyb⟩⟩)
      intro a ha
      by_contra hna
      have hW2_ne : (Ω ∩ W2).Nonempty := by
        obtain ⟨y, hyV⟩ := hU_ne a
        exact ⟨y, hyV.2, Set.mem_biUnion ha (Set.mem_iUnion.mpr ⟨hna, hyV⟩)⟩
      obtain ⟨y, _, hy12⟩ := hconn.isPreconnected W1 W2 hW1_open hW2_open hcov_W hW1_ne hW2_ne
      rw [hdisj] at hy12
      exact hy12
    -- Step 4: Mean difference bound along overlap paths from a0
    have hmean_diff : ∀ a : closure Ω, Reach a →
        ∃ K : ℝ, 0 ≤ K ∧ ∀ (w : Space (n + 1) → ℝ) (Dw : Space (n + 1) → Fin (n + 1) → ℝ),
          MemLp w 2 (volume.restrict Ω) →
          (∀ j : Fin (n + 1), MemLp (fun y => Dw y j) 2 (volume.restrict Ω) ∧
            IsWeakPartial Ω j w (fun y => Dw y j)) →
          (setAvg (V a) w - setAvg (V a0) w) ^ 2 ≤
            K * ∫ y in Ω, ∑ j : Fin (n + 1), (Dw y j) ^ 2 := by
      intro a hra
      induction hra with
      | refl =>
        exact ⟨0, le_rfl, fun w Dw _ _ => by simp⟩
      | @tail b c _ hadj ih =>
        obtain ⟨K_b, hKb_nn, hKb⟩ := ih
        obtain ⟨_hb, _hc, hbc_ne⟩ := hadj
        have hbc_open : IsOpen (V b ∩ V c) := (hV_open b).inter (hV_open c)
        have hbc_sub : V b ∩ V c ⊆ Ω := Set.inter_subset_left.trans (hV_sub b)
        have hbc_fin : volume (V b ∩ V c) < ⊤ := (hbdd.subset hbc_sub).measure_lt_top
        have hvol_pos : 0 < (volume (V b ∩ V c)).toReal :=
          ENNReal.toReal_pos (hbc_open.measure_pos volume hbc_ne).ne' hbc_fin.ne
        set K_c : ℝ := 4 * (C_of b + C_of c) / (volume (V b ∩ V c)).toReal + 2 * K_b
        have hKc_nn : 0 ≤ K_c := by
          have : 0 ≤ C_of b + C_of c := add_nonneg (hC_nn b) (hC_nn c)
          positivity
        refine ⟨K_c, hKc_nn, fun w Dw hw hDw => ?_⟩
        set E : ℝ := ∫ y in Ω, ∑ j : Fin (n + 1), (Dw y j) ^ 2
        have hVb_fin : volume (V b) < ⊤ := (hbdd.subset (hV_sub b)).measure_lt_top
        have hVc_fin : volume (V c) < ⊤ := (hbdd.subset (hV_sub c)).measure_lt_top
        have hw_Vb : MemLp w 2 (volume.restrict (V b)) :=
          hw.mono_measure (Measure.restrict_mono (hV_sub b) le_rfl)
        have hw_Vc : MemLp w 2 (volume.restrict (V c)) :=
          hw.mono_measure (Measure.restrict_mono (hV_sub c) le_rfl)
        have : IsFiniteMeasure (volume.restrict (V b ∩ V c)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hbc_fin⟩
        have : IsFiniteMeasure (volume.restrict (V b)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hVb_fin⟩
        have : IsFiniteMeasure (volume.restrict (V c)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hVc_fin⟩
        have hbc_step : (volume (V b ∩ V c)).toReal * (setAvg (V c) w - setAvg (V b) w) ^ 2 ≤
            2 * (C_of b + C_of c) * E := by
          have h1_int : IntegrableOn (fun y => (w y - setAvg (V b) w) ^ 2) (V b) volume :=
            (hw_Vb.sub (memLp_const _)).integrable_sq
          have h2_int : IntegrableOn (fun y => (w y - setAvg (V c) w) ^ 2) (V c) volume :=
            (hw_Vc.sub (memLp_const _)).integrable_sq
          have hsum_int : Integrable (fun y =>
              2 * (w y - setAvg (V b) w) ^ 2 + 2 * (w y - setAvg (V c) w) ^ 2)
              (volume.restrict (V b ∩ V c)) :=
            ((h1_int.mono_set Set.inter_subset_left).const_mul 2).add
              ((h2_int.mono_set Set.inter_subset_right).const_mul 2)
          have hmono := setIntegral_mono_on (integrable_const ((setAvg (V c) w - setAvg (V b) w) ^ 2))
            hsum_int hbc_open.measurableSet fun y _ => by
              nlinarith [sq_nonneg ((w y - setAvg (V b) w) + (w y - setAvg (V c) w))]
          rw [integral_add ((h1_int.mono_set Set.inter_subset_left).const_mul 2)
            ((h2_int.mono_set Set.inter_subset_right).const_mul 2),
            integral_const_mul, integral_const_mul] at hmono
          simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ] at hmono
          have hs1 : (∫ y in V b ∩ V c, (w y - setAvg (V b) w) ^ 2) ≤
              ∫ y in V b, (w y - setAvg (V b) w) ^ 2 :=
            setIntegral_mono_set h1_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
              (Filter.Eventually.of_forall Set.inter_subset_left)
          have hs2 : (∫ y in V b ∩ V c, (w y - setAvg (V c) w) ^ 2) ≤
              ∫ y in V c, (w y - setAvg (V c) w) ^ 2 :=
            setIntegral_mono_set h2_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)
              (Filter.Eventually.of_forall Set.inter_subset_right)
          have hpb := hC_poinc b w Dw hw hDw
          have hpc := hC_poinc c w Dw hw hDw
          linarith
        have hstep_div : (setAvg (V c) w - setAvg (V b) w) ^ 2 ≤
            2 * (C_of b + C_of c) / (volume (V b ∩ V c)).toReal * E := by
          rw [show 2 * (C_of b + C_of c) / (volume (V b ∩ V c)).toReal * E =
            (2 * (C_of b + C_of c) * E) / (volume (V b ∩ V c)).toReal by ring,
            le_div_iff₀ hvol_pos]
          linarith
        have htri : (setAvg (V c) w - setAvg (V a0) w) ^ 2 ≤
            2 * (setAvg (V c) w - setAvg (V b) w) ^ 2 +
            2 * (setAvg (V b) w - setAvg (V a0) w) ^ 2 := by
          nlinarith [sq_nonneg ((setAvg (V c) w - setAvg (V b) w) - (setAvg (V b) w - setAvg (V a0) w))]
        have hprev := hKb w Dw hw hDw
        dsimp only [K_c]
        have hcalc : 2 * (2 * (C_of b + C_of c) / (volume (V b ∩ V c)).toReal * E) =
            (4 * (C_of b + C_of c) / (volume (V b ∩ V c)).toReal) * E := by ring
        linarith
    have hK_all : ∀ a : closure Ω, ∃ K : ℝ, 0 ≤ K ∧
        (a ∈ s → ∀ (w : Space (n + 1) → ℝ) (Dw : Space (n + 1) → Fin (n + 1) → ℝ),
          MemLp w 2 (volume.restrict Ω) →
          (∀ j : Fin (n + 1), MemLp (fun y => Dw y j) 2 (volume.restrict Ω) ∧
            IsWeakPartial Ω j w (fun y => Dw y j)) →
          (setAvg (V a) w - setAvg (V a0) w) ^ 2 ≤
            K * ∫ y in Ω, ∑ j : Fin (n + 1), (Dw y j) ^ 2) := fun a => by
      by_cases ha : a ∈ s
      · obtain ⟨K, hK_nn, hK⟩ := hmean_diff a (hall_reach a ha)
        exact ⟨K, hK_nn, fun _ => hK⟩
      · exact ⟨0, le_rfl, fun h => (ha h).elim⟩
    choose K_of hK_nn hK_bound using hK_all
    -- Step 5: Assemble global constant C_P
    set C_P : ℝ := ∑ a ∈ s, (2 * C_of a + 2 * (volume (V a)).toReal * K_of a)
    have hCP_nn : 0 ≤ C_P := Finset.sum_nonneg fun a _ =>
      add_nonneg (mul_nonneg two_pos.le (hC_nn a))
        (mul_nonneg (mul_nonneg two_pos.le ENNReal.toReal_nonneg) (hK_nn a))
    refine ⟨C_P, hCP_nn, fun v Dv hv_H1 hv_div => ?_⟩
    have hΩ_fin : volume Ω < ⊤ := hbdd.measure_lt_top
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by rw [Measure.restrict_apply_univ]; exact hΩ_fin⟩
    have hzero_mean := integral_eq_zero_of_divFree hopen hbdd hv_div
    -- Per-component scalar Poincare
    have hcomp_poinc : ∀ i : Fin (n + 1),
        (∫ x in Ω, (v x i) ^ 2) ≤ C_P * ∫ x in Ω, ∑ j : Fin (n + 1), (Dv x i j) ^ 2 := by
      intro i
      let w : Space (n + 1) → ℝ := fun x => v x i
      let Dw : Space (n + 1) → Fin (n + 1) → ℝ := fun x j => Dv x i j
      have hw : MemLp w 2 (volume.restrict Ω) := hv_H1.1 i
      have hDw : ∀ j, MemLp (fun x => Dw x j) 2 (volume.restrict Ω) ∧ IsWeakPartial Ω j w (fun x => Dw x j) :=
        fun j => hv_H1.2 i j
      have havg0 : setAvg Ω w = 0 := by
        dsimp [setAvg, w]; rw [hzero_mean i, mul_zero]
      have hle_m0 : (∫ x in Ω, (w x) ^ 2) ≤ ∫ x in Ω, (w x - setAvg (V a0) w) ^ 2 := by
        have h := variance_le_const hΩ_fin hw (setAvg (V a0) w)
        simpa [havg0] using h
      have hsub_sum : (∫ x in Ω, (w x - setAvg (V a0) w) ^ 2) ≤
          ∑ a ∈ s, ∫ x in V a, (w x - setAvg (V a0) w) ^ 2 := by
        conv_lhs => rw [hΩ_eq_U]
        exact setIntegral_biUnion_finset_le s V (fun a _ => (hV_open a).measurableSet)
          (fun a _ => hV_sub a) (fun _ => sq_nonneg _) ((hw.sub (memLp_const _)).integrable_sq)
      have heach : ∀ a ∈ s, (∫ x in V a, (w x - setAvg (V a0) w) ^ 2) ≤
          (2 * C_of a + 2 * (volume (V a)).toReal * K_of a) * ∫ x in Ω, ∑ j : Fin (n + 1), (Dw x j) ^ 2 := by
        intro a ha
        have hVa_fin : volume (V a) < ⊤ := (hbdd.subset (hV_sub a)).measure_lt_top
        have : IsFiniteMeasure (volume.restrict (V a)) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hVa_fin⟩
        have hw_Va : MemLp w 2 (volume.restrict (V a)) :=
          hw.mono_measure (Measure.restrict_mono (hV_sub a) le_rfl)
        have h1_int : IntegrableOn (fun x => (w x - setAvg (V a) w) ^ 2) (V a) volume :=
          (hw_Va.sub (memLp_const _)).integrable_sq
        have hsum_int : Integrable (fun x =>
            2 * (w x - setAvg (V a) w) ^ 2 + 2 * (setAvg (V a) w - setAvg (V a0) w) ^ 2)
            (volume.restrict (V a)) :=
          (h1_int.const_mul 2).add (integrable_const (2 * (setAvg (V a) w - setAvg (V a0) w) ^ 2))
        have h0_int : IntegrableOn (fun x => (w x - setAvg (V a0) w) ^ 2) (V a) volume :=
          (hw_Va.sub (memLp_const _)).integrable_sq
        have hmono := setIntegral_mono_on h0_int
          hsum_int (hV_open a).measurableSet fun x _ => by
            nlinarith [sq_nonneg ((w x - setAvg (V a) w) - (setAvg (V a) w - setAvg (V a0) w))]
        rw [integral_add (h1_int.const_mul 2) (integrable_const _), integral_const_mul] at hmono
        simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ] at hmono
        have hp_a := hC_poinc a w Dw hw hDw
        have hk_a := hK_bound a ha w Dw hw hDw
        have hmul_k := mul_le_mul_of_nonneg_left hk_a (show 0 ≤ 2 * (volume (V a)).toReal by positivity)
        linarith
      calc
        (∫ x in Ω, (v x i) ^ 2) ≤ ∫ x in Ω, (w x - setAvg (V a0) w) ^ 2 := hle_m0
        _ ≤ ∑ a ∈ s, ∫ x in V a, (w x - setAvg (V a0) w) ^ 2 := hsub_sum
        _ ≤ ∑ a ∈ s, (2 * C_of a + 2 * (volume (V a)).toReal * K_of a) *
              ∫ x in Ω, ∑ j : Fin (n + 1), (Dw x j) ^ 2 := Finset.sum_le_sum heach
        _ = C_P * ∫ x in Ω, ∑ j : Fin (n + 1), (Dv x i j) ^ 2 := by rw [← Finset.sum_mul]
    rw [integral_finsetSum _ fun i _ => (hv_H1.1 i).integrable_sq,
      integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hv_H1.2 i j).1.integrable_sq,
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hcomp_poinc i

end
end OMA.P_arxiv_2404_18333_R1_H3_Poincare

namespace OMA.P_arxiv_2404_18333_R1_H3

open OMA.S_arxiv_2404_18333
open MeasureTheory Set Filter
open scoped Topology ContDiff

noncomputable section

-- Section 1: Pointwise Frobenius inequalities and L2 helper lemmas

private lemma frobeniusNorm_sq {d : ℕ} (A : Fin d → Fin d → ℝ) :
    (frobeniusNorm A) ^ 2 = ∑ i : Fin d, ∑ j : Fin d, A i j ^ 2 := by
  unfold frobeniusNorm
  apply Real.sq_sqrt
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

private lemma frobeniusNorm_nonneg {d : ℕ} (A : Fin d → Fin d → ℝ) :
    0 ≤ frobeniusNorm A := Real.sqrt_nonneg _

private lemma frob_inner_le_mul {d : ℕ} (A B : Fin d → Fin d → ℝ) :
    |∑ i : Fin d, ∑ j : Fin d, A i j * B i j| ≤ frobeniusNorm A * frobeniusNorm B := by
  have hcs := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Fin d × Fin d))
    (fun p => |A p.1 p.2|) (fun p => |B p.1 p.2|)
  have hsum : |∑ i : Fin d, ∑ j : Fin d, A i j * B i j| ≤
      ∑ p : Fin d × Fin d, |A p.1 p.2| * |B p.1 p.2| := by
    rw [Fintype.sum_prod_type]
    calc
      |∑ i : Fin d, ∑ j : Fin d, A i j * B i j|
          ≤ ∑ i : Fin d, |∑ j : Fin d, A i j * B i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ∑ j : Fin d, |A i j * B i j| :=
          Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, ∑ j : Fin d, |A i j| * |B i j| := by
          simp only [abs_mul]
  have hA : Real.sqrt (∑ p : Fin d × Fin d, |A p.1 p.2| ^ 2) = frobeniusNorm A := by
    unfold frobeniusNorm
    rw [Fintype.sum_prod_type]
    simp only [sq_abs]
  have hB : Real.sqrt (∑ p : Fin d × Fin d, |B p.1 p.2| ^ 2) = frobeniusNorm B := by
    unfold frobeniusNorm
    rw [Fintype.sum_prod_type]
    simp only [sq_abs]
  rw [hA, hB] at hcs
  exact hsum.trans hcs

private lemma sqrt_frob_convex {d : ℕ} (ε : ℝ) (A B : Fin d → Fin d → ℝ) :
    Real.sqrt ((frobeniusNorm (fun i j => (1 / 2 : ℝ) * A i j + (1 / 2 : ℝ) * B i j)) ^ 2 + ε ^ 2) ≤
      (1 / 2 : ℝ) * Real.sqrt ((frobeniusNorm A) ^ 2 + ε ^ 2) +
      (1 / 2 : ℝ) * Real.sqrt ((frobeniusNorm B) ^ 2 + ε ^ 2) := by
  set rA := Real.sqrt ((frobeniusNorm A) ^ 2 + ε ^ 2)
  set rB := Real.sqrt ((frobeniusNorm B) ^ 2 + ε ^ 2)
  have hrA : 0 ≤ rA := Real.sqrt_nonneg _
  have hrB : 0 ≤ rB := Real.sqrt_nonneg _
  have hrA_sq : rA ^ 2 = (frobeniusNorm A) ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hrB_sq : rB ^ 2 = (frobeniusNorm B) ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hcs_ab : ∑ i : Fin d, ∑ j : Fin d, A i j * B i j ≤ frobeniusNorm A * frobeniusNorm B :=
    (le_abs_self _).trans (frob_inner_le_mul A B)
  have hprod_le : frobeniusNorm A * frobeniusNorm B + ε ^ 2 ≤ rA * rB := by
    have hsq : (frobeniusNorm A * frobeniusNorm B + ε ^ 2) ^ 2 ≤ (rA * rB) ^ 2 := by
      rw [mul_pow, hrA_sq, hrB_sq]
      nlinarith [sq_nonneg (frobeniusNorm A * ε - frobeniusNorm B * ε)]
    nlinarith [mul_nonneg hrA hrB]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [frobeniusNorm_sq]
  have hmid : ∑ i : Fin d, ∑ j : Fin d, ((1 / 2 : ℝ) * A i j + (1 / 2 : ℝ) * B i j) ^ 2 =
      (1 / 4 : ℝ) * (frobeniusNorm A) ^ 2 + (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, A i j * B i j) +
      (1 / 4 : ℝ) * (frobeniusNorm B) ^ 2 := by
    rw [frobeniusNorm_sq, frobeniusNorm_sq]
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [hmid]
  nlinarith [hrA_sq, hrB_sq, hcs_ab, hprod_le]

private lemma sqrt_frob_lip {d : ℕ} (ε : ℝ) (A B : Fin d → Fin d → ℝ) :
    |Real.sqrt ((frobeniusNorm A) ^ 2 + ε ^ 2) - Real.sqrt ((frobeniusNorm B) ^ 2 + ε ^ 2)| ≤
      frobeniusNorm (fun i j => A i j - B i j) := by
  have htri1 : frobeniusNorm A ≤ frobeniusNorm B + frobeniusNorm (fun i j => A i j - B i j) := by
    have h1 : (frobeniusNorm A) ^ 2 =
        (frobeniusNorm B) ^ 2 + (frobeniusNorm (fun i j => A i j - B i j)) ^ 2 +
        2 * (∑ i : Fin d, ∑ j : Fin d, B i j * (A i j - B i j)) := by
      rw [frobeniusNorm_sq, frobeniusNorm_sq, frobeniusNorm_sq]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hcs := (le_abs_self _).trans (frob_inner_le_mul B (fun i j => A i j - B i j))
    have hnn : 0 ≤ frobeniusNorm B + frobeniusNorm (fun i j => A i j - B i j) := by
      exact add_nonneg (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)
    nlinarith [frobeniusNorm_nonneg A]
  have htri2 : frobeniusNorm B ≤ frobeniusNorm A + frobeniusNorm (fun i j => A i j - B i j) := by
    have hsym : frobeniusNorm (fun i j => B i j - A i j) = frobeniusNorm (fun i j => A i j - B i j) := by
      unfold frobeniusNorm; congr 1
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h1 : (frobeniusNorm B) ^ 2 =
        (frobeniusNorm A) ^ 2 + (frobeniusNorm (fun i j => B i j - A i j)) ^ 2 +
        2 * (∑ i : Fin d, ∑ j : Fin d, A i j * (B i j - A i j)) := by
      rw [frobeniusNorm_sq, frobeniusNorm_sq, frobeniusNorm_sq]
      simp only [Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hcs := (le_abs_self _).trans (frob_inner_le_mul A (fun i j => B i j - A i j))
    rw [hsym] at h1 hcs
    have hnn : 0 ≤ frobeniusNorm A + frobeniusNorm (fun i j => A i j - B i j) :=
      add_nonneg (frobeniusNorm_nonneg _) (frobeniusNorm_nonneg _)
    nlinarith [frobeniusNorm_nonneg B]
  have hdiff : |frobeniusNorm A - frobeniusNorm B| ≤ frobeniusNorm (fun i j => A i j - B i j) :=
    abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  have hsqrt_lip : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      |Real.sqrt (a ^ 2 + ε ^ 2) - Real.sqrt (b ^ 2 + ε ^ 2)| ≤ |a - b| := by
    intro a b ha hb
    set ra := Real.sqrt (a ^ 2 + ε ^ 2)
    set rb := Real.sqrt (b ^ 2 + ε ^ 2)
    have hra : 0 ≤ ra := Real.sqrt_nonneg _
    have hrb : 0 ≤ rb := Real.sqrt_nonneg _
    have hra2 : ra ^ 2 = a ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
    have hrb2 : rb ^ 2 = b ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
    have h1 : a ≤ ra := by nlinarith [sq_nonneg ε]
    have h2 : b ≤ rb := by nlinarith [sq_nonneg ε]
    have hmul : (ra - rb) * (ra + rb) = (a - b) * (a + b) := by nlinarith [hra2, hrb2]
    by_cases hsum : ra + rb = 0
    · have : ra = 0 := by linarith
      have : rb = 0 := by linarith
      simp [this, ‹ra = 0›]
    · have hpos : 0 < ra + rb := lt_of_le_of_ne (add_nonneg hra hrb) (Ne.symm hsum)
      have habs : |ra - rb| * (ra + rb) = |a - b| * (a + b) := by
        have := congrArg abs hmul
        rw [abs_mul, abs_mul, abs_of_pos hpos, abs_of_nonneg (add_nonneg ha hb)] at this
        exact this
      nlinarith [abs_nonneg (a - b)]
  exact (hsqrt_lip _ _ (frobeniusNorm_nonneg A) (frobeniusNorm_nonneg B)).trans hdiff

private lemma frob_monotone_eps {d : ℕ} {ε : ℝ} (hε : 0 < ε) (A B : Fin d → Fin d → ℝ) :
    frobeniusNorm A - frobeniusNorm B -
      (∑ i : Fin d, ∑ j : Fin d, A i j * (A i j - B i j)) /
        Real.sqrt ((frobeniusNorm A) ^ 2 + ε ^ 2) ≤ ε := by
  set rA := Real.sqrt ((frobeniusNorm A) ^ 2 + ε ^ 2)
  set rB := Real.sqrt ((frobeniusNorm B) ^ 2 + ε ^ 2)
  have hrA_pos : 0 < rA := Real.sqrt_pos.mpr (by positivity)
  have hrB_nn : 0 ≤ rB := Real.sqrt_nonneg _
  have hrA_sq : rA ^ 2 = (frobeniusNorm A) ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have hrB_sq : rB ^ 2 = (frobeniusNorm B) ^ 2 + ε ^ 2 := Real.sq_sqrt (by positivity)
  have h1 : frobeniusNorm A ≤ rA := by nlinarith [frobeniusNorm_nonneg A, sq_nonneg ε]
  have h2 : rB ≤ frobeniusNorm B + ε := by
    nlinarith [frobeniusNorm_nonneg B, sq_nonneg (frobeniusNorm B + ε)]
  have hcs : ∑ i : Fin d, ∑ j : Fin d, A i j * B i j ≤ frobeniusNorm A * frobeniusNorm B :=
    (le_abs_self _).trans (frob_inner_le_mul A B)
  have hAB : frobeniusNorm A * frobeniusNorm B + ε ^ 2 ≤ rA * rB := by
    have hsq : (frobeniusNorm A * frobeniusNorm B + ε ^ 2) ^ 2 ≤ (rA * rB) ^ 2 := by
      rw [mul_pow, hrA_sq, hrB_sq]
      nlinarith [sq_nonneg (frobeniusNorm A * ε - frobeniusNorm B * ε)]
    nlinarith [mul_nonneg hrA_pos.le hrB_nn]
  have hnum : ∑ i : Fin d, ∑ j : Fin d, A i j * (A i j - B i j) =
      (frobeniusNorm A) ^ 2 - ∑ i : Fin d, ∑ j : Fin d, A i j * B i j := by
    rw [frobeniusNorm_sq, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hkey : -(∑ i : Fin d, ∑ j : Fin d, A i j * (A i j - B i j)) / rA ≤ rB - rA := by
    rw [div_le_iff₀ hrA_pos]
    rw [hnum]
    nlinarith [hrA_sq, hcs, hAB]
  rw [neg_div] at hkey
  linarith

private lemma lp_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℝ 2 μ) : ‖u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  have h := L2.inner_def (𝕜 := ℝ) u u
  rw [real_inner_self_eq_norm_sq] at h
  rw [h]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [sq]

private lemma lp_sub_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v : Lp ℝ 2 μ) : ‖u - v‖ ^ 2 = ∫ x, (u x - v x) ^ 2 ∂μ := by
  rw [lp_norm_sq_eq_integral (u - v)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub u v] with x hx
  rw [hx]; rfl

private lemma memLp_to_norm_sq_eq_integral {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℝ} (hu : MemLp u 2 μ) : ‖hu.toLp u‖ ^ 2 = ∫ x, (u x) ^ 2 ∂μ := by
  rw [lp_norm_sq_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [hu.coeFn_toLp] with x hx
  rw [hx]

private lemma integrable_mul_of_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u v : α → ℝ} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun x => u x * v x) μ :=
  hu.integrable_mul hv

private lemma abs_integral_mul_le_lp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u v : Lp ℝ 2 μ) : |∫ x, u x * v x ∂μ| ≤ ‖u‖ * ‖v‖ := by
  have h := L2.inner_def (𝕜 := ℝ) u v
  have hcs := abs_real_inner_le_norm u v
  rw [h] at hcs
  have heq : (∫ x, inner ℝ (u x) (v x) ∂μ) = ∫ x, u x * v x ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp [mul_comm]
  rwa [heq] at hcs

private lemma memLp_contDiff_compact {d : ℕ} {Ω : Set (Space d)} [IsFiniteMeasure (volume.restrict Ω)]
    {φ : Space d → ℝ} (hcont : Continuous φ) (hcomp : HasCompactSupport φ) :
    MemLp φ 2 (volume.restrict Ω) := by
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcomp
  have hC' : ∀ x, ‖φ x‖ ≤ C := fun x => by
    have := hC x
    simpa [Real.norm_eq_abs] using this
  exact MemLp.of_bound hcont.aestronglyMeasurable C (Filter.Eventually.of_forall hC')

private lemma isWeakPartial_congr_ae {d : ℕ} {Ω : Set (Space d)} {j : Fin d}
    {u₁ u₂ w₁ w₂ : Space d → ℝ}
    (hu : u₁ =ᵐ[volume.restrict Ω] u₂) (hw : w₁ =ᵐ[volume.restrict Ω] w₂)
    (h : IsWeakPartial Ω j u₁ w₁) : IsWeakPartial Ω j u₂ w₂ := by
  intro φ hφ hc hs
  have h1 : (∫ x in Ω, u₁ x * coordinateDerivative j φ x) =
      ∫ x in Ω, u₂ x * coordinateDerivative j φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hu] with x hx; rw [hx]
  have h2 : (∫ x in Ω, w₁ x * φ x) = ∫ x in Ω, w₂ x * φ x := by
    refine integral_congr_ae ?_
    filter_upwards [hw] with x hx; rw [hx]
  rw [← h1, ← h2]
  exact h φ hφ hc hs

private lemma isH1_congr_ae {d : ℕ} {Ω : Set (Space d)}
    {u₁ u₂ : Field d} {D₁ D₂ : Gradient d}
    (hu : ∀ i, (fun x => u₁ x i) =ᵐ[volume.restrict Ω] (fun x => u₂ x i))
    (hD : ∀ i j, (fun x => D₁ x i j) =ᵐ[volume.restrict Ω] (fun x => D₂ x i j))
    (h : IsH1WithGradient Ω u₁ D₁) : IsH1WithGradient Ω u₂ D₂ := by
  refine ⟨fun i => (h.1 i).ae_eq (hu i), fun i j => ⟨(h.2 i j).1.ae_eq (hD i j),
    isWeakPartial_congr_ae (hu i) (hD i j) (h.2 i j).2⟩⟩

private lemma divFree_congr_ae {d : ℕ} {Ω : Set (Space d)}
    {u₁ u₂ : Field d}
    (hu : ∀ i, (fun x => u₁ x i) =ᵐ[volume.restrict Ω] (fun x => u₂ x i))
    (h : HasZeroDivergenceAndNormalTrace Ω u₁) : HasZeroDivergenceAndNormalTrace Ω u₂ := by
  intro φ hφ hc
  have h1 : (∫ x in Ω, ∑ i : Fin d, u₁ x i * coordinateDerivative i φ x) =
      ∫ x in Ω, ∑ i : Fin d, u₂ x i * coordinateDerivative i φ x := by
    refine integral_congr_ae ?_
    have hall : ∀ᵐ x ∂(volume.restrict Ω), ∀ i : Fin d, u₁ x i = u₂ x i :=
      ae_all_iff.mpr hu
    filter_upwards [hall] with x hx
    refine Finset.sum_congr rfl fun i _ => by rw [hx i]
  rw [← h1]; exact h φ hφ hc

-- Section 4: Strongly convex regularized minimization + Euler-Lagrange + O(eps) convergence

private abbrev State (d : ℕ) (Ω : Set (Space d)) :=
  (Fin d → Lp ℝ 2 (volume.restrict Ω)) × (Fin d → Fin d → Lp ℝ 2 (volume.restrict Ω))

private abbrev rawField {d : ℕ} {Ω : Set (Space d)} (p : State d Ω) : Field d :=
  fun x i => (p.1 i : Space d → ℝ) x

private abbrev rawGrad {d : ℕ} {Ω : Set (Space d)} (p : State d Ω) : Gradient d :=
  fun x i j => (p.2 i j : Space d → ℝ) x

private def Admissible {d : ℕ} (Ω : Set (Space d)) (p : State d Ω) : Prop :=
  IsH1WithGradient Ω (rawField p) (rawGrad p) ∧ HasZeroDivergenceAndNormalTrace Ω (rawField p)

private lemma admissible_zero {d : ℕ} {Ω : Set (Space d)} :
    Admissible Ω (0 : State d Ω) := by
  have hz1 : ∀ i, (fun x => rawField (0 : State d Ω) x i) =ᵐ[volume.restrict Ω] (fun _ => (0 : ℝ)) :=
    fun i => Lp.coeFn_zero ℝ 2 (volume.restrict Ω)
  have hz2 : ∀ i j, (fun x => rawGrad (0 : State d Ω) x i j) =ᵐ[volume.restrict Ω] (fun _ => (0 : ℝ)) :=
    fun i j => Lp.coeFn_zero ℝ 2 (volume.restrict Ω)
  have h0_H1 : IsH1WithGradient Ω (fun _ _ => 0) (fun _ _ _ => 0) :=
    ⟨fun _ => MemLp.zero, fun _ _ => ⟨MemLp.zero, fun φ _ _ _ => by simp⟩⟩
  have h0_div : HasZeroDivergenceAndNormalTrace Ω (fun _ _ => 0) :=
    fun φ _ _ => by simp
  exact ⟨isH1_congr_ae (fun i => (hz1 i).symm) (fun i j => (hz2 i j).symm) h0_H1,
    divFree_congr_ae (fun i => (hz1 i).symm) h0_div⟩

private lemma admissible_add {d : ℕ} {Ω : Set (Space d)} [IsFiniteMeasure (volume.restrict Ω)]
    {p q : State d Ω} (hp : Admissible Ω p) (hq : Admissible Ω q) :
    Admissible Ω (p + q) := by
  have hadd1 : ∀ i, (fun x => rawField (p + q) x i) =ᵐ[volume.restrict Ω]
      (fun x => rawField p x i + rawField q x i) := fun i => Lp.coeFn_add (p.1 i) (q.1 i)
  have hadd2 : ∀ i j, (fun x => rawGrad (p + q) x i j) =ᵐ[volume.restrict Ω]
      (fun x => rawGrad p x i j + rawGrad q x i j) := fun i j => Lp.coeFn_add (p.2 i j) (q.2 i j)
  have hH1 : IsH1WithGradient Ω (fun x i => rawField p x i + rawField q x i)
      (fun x i j => rawGrad p x i j + rawGrad q x i j) := by
    refine ⟨fun i => (hp.1.1 i).add (hq.1.1 i), fun i j => ⟨(hp.1.2 i j).1.add (hq.1.2 i j).1, ?_⟩⟩
    intro φ hφ hc hs
    have hdφ : MemLp (coordinateDerivative j φ) 2 (volume.restrict Ω) := by
      have hcd : Continuous (coordinateDerivative j φ) := by
        unfold coordinateDerivative
        exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      have hcs : HasCompactSupport (coordinateDerivative j φ) :=
        hcomp_deriv_aux hφ hc
      exact memLp_contDiff_compact hcd hcs
    have hφL2 : MemLp φ 2 (volume.restrict Ω) := memLp_contDiff_compact hφ.continuous hc
    have hL : (∫ x in Ω, (rawField p x i + rawField q x i) * coordinateDerivative j φ x) =
        (∫ x in Ω, rawField p x i * coordinateDerivative j φ x) +
        (∫ x in Ω, rawField q x i * coordinateDerivative j φ x) := by
      simp_rw [add_mul]
      exact integral_add (integrable_mul_of_memLp (hp.1.1 i) hdφ) (integrable_mul_of_memLp (hq.1.1 i) hdφ)
    have hR : (∫ x in Ω, (rawGrad p x i j + rawGrad q x i j) * φ x) =
        (∫ x in Ω, rawGrad p x i j * φ x) + (∫ x in Ω, rawGrad q x i j * φ x) := by
      simp_rw [add_mul]
      exact integral_add (integrable_mul_of_memLp (hp.1.2 i j).1 hφL2) (integrable_mul_of_memLp (hq.1.2 i j).1 hφL2)
    rw [hL, hR, (hp.1.2 i j).2 φ hφ hc hs, (hq.1.2 i j).2 φ hφ hc hs]; ring
  have hdiv : HasZeroDivergenceAndNormalTrace Ω (fun x i => rawField p x i + rawField q x i) := by
    intro φ hφ hc
    have hdφ : ∀ i, MemLp (coordinateDerivative i φ) 2 (volume.restrict Ω) := fun i => by
      have hcd : Continuous (coordinateDerivative i φ) := by
        unfold coordinateDerivative
        exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
      exact memLp_contDiff_compact hcd (hcomp_deriv_aux hφ hc)
    have hsum : (∫ x in Ω, ∑ i : Fin d, (rawField p x i + rawField q x i) * coordinateDerivative i φ x) =
        (∫ x in Ω, ∑ i : Fin d, rawField p x i * coordinateDerivative i φ x) +
        (∫ x in Ω, ∑ i : Fin d, rawField q x i * coordinateDerivative i φ x) := by
      have heq : (fun x => ∑ i : Fin d, (rawField p x i + rawField q x i) * coordinateDerivative i φ x) =
          (fun x => (∑ i : Fin d, rawField p x i * coordinateDerivative i φ x) +
            (∑ i : Fin d, rawField q x i * coordinateDerivative i φ x)) := by
        ext x; simp only [add_mul, Finset.sum_add_distrib]
      rw [heq]
      exact integral_add
        (integrable_finsetSum _ fun i _ => integrable_mul_of_memLp (hp.1.1 i) (hdφ i))
        (integrable_finsetSum _ fun i _ => integrable_mul_of_memLp (hq.1.1 i) (hdφ i))
    rw [hsum, hp.2 φ hφ hc, hq.2 φ hφ hc, add_zero]
  exact ⟨isH1_congr_ae (fun i => (hadd1 i).symm) (fun i j => (hadd2 i j).symm) hH1,
    divFree_congr_ae (fun i => (hadd1 i).symm) hdiv⟩
where
  hcomp_deriv_aux {j : Fin d} {φ : Space d → ℝ} (_ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) :
      HasCompactSupport (coordinateDerivative j φ) := by
    refine HasCompactSupport.of_support_subset_isCompact hc ?_
    intro x hx
    by_contra hnot
    have hmem : x ∈ (tsupport φ)ᶜ := hnot
    have hopen : IsOpen (tsupport φ)ᶜ := isClosed_tsupport φ |>.isOpen_compl
    have hev : φ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hopen.mem_nhds hmem] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    have hfd : fderiv ℝ φ x = 0 := by
      rw [hev.fderiv_eq]; simp
    exact hx (by simp [coordinateDerivative, hfd])

private lemma admissible_smul {d : ℕ} {Ω : Set (Space d)} [IsFiniteMeasure (volume.restrict Ω)]
    (c : ℝ) {p : State d Ω} (hp : Admissible Ω p) :
    Admissible Ω (c • p) := by
  have hsm1 : ∀ i, (fun x => rawField (c • p) x i) =ᵐ[volume.restrict Ω]
      (fun x => c * rawField p x i) := fun i => by
    filter_upwards [Lp.coeFn_smul c (p.1 i)] with x hx; exact hx
  have hsm2 : ∀ i j, (fun x => rawGrad (c • p) x i j) =ᵐ[volume.restrict Ω]
      (fun x => c * rawGrad p x i j) := fun i j => by
    filter_upwards [Lp.coeFn_smul c (p.2 i j)] with x hx; exact hx
  have hH1 : IsH1WithGradient Ω (fun x i => c * rawField p x i)
      (fun x i j => c * rawGrad p x i j) := by
    refine ⟨fun i => (hp.1.1 i).const_mul c, fun i j => ⟨(hp.1.2 i j).1.const_mul c, ?_⟩⟩
    intro φ hφ hc hs
    have h1 : (∫ x in Ω, (c * rawField p x i) * coordinateDerivative j φ x) =
        c * ∫ x in Ω, rawField p x i * coordinateDerivative j φ x := by
      simp_rw [mul_assoc]; exact integral_const_mul c _
    have h2 : (∫ x in Ω, (c * rawGrad p x i j) * φ x) =
        c * ∫ x in Ω, rawGrad p x i j * φ x := by
      simp_rw [mul_assoc]; exact integral_const_mul c _
    rw [h1, h2, (hp.1.2 i j).2 φ hφ hc hs]; ring
  have hdiv : HasZeroDivergenceAndNormalTrace Ω (fun x i => c * rawField p x i) := by
    intro φ hφ hc
    have h1 : (∫ x in Ω, ∑ i : Fin d, (c * rawField p x i) * coordinateDerivative i φ x) =
        c * ∫ x in Ω, ∑ i : Fin d, rawField p x i * coordinateDerivative i φ x := by
      have : (fun x => ∑ i : Fin d, (c * rawField p x i) * coordinateDerivative i φ x) =
          (fun x => c * ∑ i : Fin d, rawField p x i * coordinateDerivative i φ x) := by
        ext x; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [this, integral_const_mul]
    rw [h1, hp.2 φ hφ hc, mul_zero]
  exact ⟨isH1_congr_ae (fun i => (hsm1 i).symm) (fun i j => (hsm2 i j).symm) hH1,
    divFree_congr_ae (fun i => (hsm1 i).symm) hdiv⟩

private lemma admissible_sub {d : ℕ} {Ω : Set (Space d)} [IsFiniteMeasure (volume.restrict Ω)]
    {p q : State d Ω} (hp : Admissible Ω p) (hq : Admissible Ω q) :
    Admissible Ω (p - q) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ q]
  exact admissible_add hp (admissible_smul (-1) hq)

private lemma admissible_isClosed {d : ℕ} {Ω : Set (Space d)} [IsFiniteMeasure (volume.restrict Ω)]
    {s : ℕ → State d Ω} {p : State d Ω}
    (hs : ∀ k, Admissible Ω (s k)) (ht : Tendsto s atTop (𝓝 p)) :
    Admissible Ω p := by
  have ht1 : ∀ i, Tendsto (fun k => (s k).1 i) atTop (𝓝 (p.1 i)) := fun i =>
    (continuous_apply i).continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp ht)
  have ht2 : ∀ i j, Tendsto (fun k => (s k).2 i j) atTop (𝓝 (p.2 i j)) := fun i j =>
    (continuous_apply j).continuousAt.tendsto.comp
      ((continuous_apply i).continuousAt.tendsto.comp (continuous_snd.continuousAt.tendsto.comp ht))
  have hcomp_deriv : ∀ {j : Fin d} {φ : Space d → ℝ}, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      MemLp (coordinateDerivative j φ) 2 (volume.restrict Ω) := fun {j φ} hφ hc => by
    have hcd : Continuous (coordinateDerivative j φ) := by
      unfold coordinateDerivative
      exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
    have hcs : HasCompactSupport (coordinateDerivative j φ) := by
      refine HasCompactSupport.of_support_subset_isCompact hc ?_
      intro x hx; by_contra hnot
      have hev : φ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport φ).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact hx (by simp [coordinateDerivative, hev.fderiv_eq])
    exact memLp_contDiff_compact hcd hcs
  have hint_lim : ∀ {u_seq : ℕ → Lp ℝ 2 (volume.restrict Ω)} {u_lim : Lp ℝ 2 (volume.restrict Ω)}
      {ψ : Space d → ℝ} (hψ : MemLp ψ 2 (volume.restrict Ω)),
      Tendsto u_seq atTop (𝓝 u_lim) →
      Tendsto (fun k => ∫ x in Ω, (u_seq k : Space d → ℝ) x * ψ x) atTop
        (𝓝 (∫ x in Ω, (u_lim : Space d → ℝ) x * ψ x)) := by
    intro u_seq u_lim ψ hψ hlim
    have hinner : ∀ u : Lp ℝ 2 (volume.restrict Ω),
        (∫ x in Ω, (u : Space d → ℝ) x * ψ x) = inner ℝ u (hψ.toLp ψ) := by
      intro u
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hψ.coeFn_toLp] with x hx
      simp [hx, mul_comm]
    simp_rw [hinner]
    exact ((continuous_id.inner continuous_const).continuousAt.tendsto).comp hlim
  refine ⟨⟨fun i => Lp.memLp (p.1 i), fun i j => ⟨Lp.memLp (p.2 i j), ?_⟩⟩, ?_⟩
  · intro φ hφ hc hsupp
    have hL := hint_lim (hcomp_deriv (j := j) hφ hc) (ht1 i)
    have hR := (hint_lim (memLp_contDiff_compact hφ.continuous hc) (ht2 i j)).neg
    have heq : (fun k => ∫ x in Ω, rawField (s k) x i * coordinateDerivative j φ x) =
        (fun k => -(∫ x in Ω, rawGrad (s k) x i j * φ x)) := by
      ext k; exact (hs k).1.2 i j |>.2 φ hφ hc hsupp
    rw [heq] at hL
    exact tendsto_nhds_unique hL hR
  · intro φ hφ hc
    have hL : Tendsto (fun k => ∫ x in Ω, ∑ i : Fin d, rawField (s k) x i * coordinateDerivative i φ x)
        atTop (𝓝 (∫ x in Ω, ∑ i : Fin d, rawField p x i * coordinateDerivative i φ x)) := by
      have hswap : ∀ q : State d Ω,
          (∫ x in Ω, ∑ i : Fin d, rawField q x i * coordinateDerivative i φ x) =
          ∑ i : Fin d, ∫ x in Ω, rawField q x i * coordinateDerivative i φ x := fun q =>
        integral_finsetSum _ fun i _ => integrable_mul_of_memLp (Lp.memLp (q.1 i)) (hcomp_deriv (j := i) hφ hc)
      simp_rw [hswap]
      exact tendsto_finsetSum _ fun i _ => hint_lim (hcomp_deriv (j := i) hφ hc) (ht1 i)
    have hz : (fun k => ∫ x in Ω, ∑ i : Fin d, rawField (s k) x i * coordinateDerivative i φ x) =
        fun _ => (0 : ℝ) := by ext k; exact (hs k).2 φ hφ hc
    rw [hz] at hL
    exact tendsto_nhds_unique hL tendsto_const_nhds

private lemma state_of_field {d : ℕ} {Ω : Set (Space d)} {v : Field d} {Dv : Gradient d}
    (h1 : IsH1WithGradient Ω v Dv) (h2 : HasZeroDivergenceAndNormalTrace Ω v) :
    ∃ p : State d Ω, Admissible Ω p ∧
      (∀ i, (fun x => rawField p x i) =ᵐ[volume.restrict Ω] (fun x => v x i)) ∧
      (∀ i j, (fun x => rawGrad p x i j) =ᵐ[volume.restrict Ω] (fun x => Dv x i j)) := by
  let p : State d Ω := (fun i => (h1.1 i).toLp _, fun i j => (h1.2 i j).1.toLp _)
  have hp1 : ∀ i, (fun x => rawField p x i) =ᵐ[volume.restrict Ω] (fun x => v x i) :=
    fun i => (h1.1 i).coeFn_toLp
  have hp2 : ∀ i j, (fun x => rawGrad p x i j) =ᵐ[volume.restrict Ω] (fun x => Dv x i j) :=
    fun i j => (h1.2 i j).1.coeFn_toLp
  exact ⟨p, ⟨isH1_congr_ae (fun i => (hp1 i).symm) (fun i j => (hp2 i j).symm) h1,
    divFree_congr_ae (fun i => (hp1 i).symm) h2⟩, hp1, hp2⟩

private lemma sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha : ∀ i ∈ s, 0 ≤ a i) : ∑ i ∈ s, (a i) ^ 2 ≤ (∑ i ∈ s, a i) ^ 2 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons k s' hk ih =>
    rw [Finset.sum_cons, Finset.sum_cons]
    have hak : 0 ≤ a k := ha k (Finset.mem_cons_self _ _)
    have hs' : 0 ≤ ∑ i ∈ s', a i := Finset.sum_nonneg fun i hi => ha i (Finset.mem_cons_of_mem hi)
    have hih := ih (fun i hi => ha i (Finset.mem_cons_of_mem hi))
    nlinarith

private abbrev regJ {d : ℕ} (Ω : Set (Space d)) (g : ℝ) (f : Field d) (ε : ℝ) (p : State d Ω) : ℝ :=
  (1 / 2 : ℝ) * (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j) ^ 2) +
  g * (∫ x in Ω, Real.sqrt ((frobeniusNorm (rawGrad p x)) ^ 2 + ε ^ 2)) -
  (∫ x in Ω, ∑ i : Fin d, f x i * rawField p x i)

private lemma regJ_hint_sq {d : ℕ} {Ω : Set (Space d)} (p : State d Ω) :
    Integrable (fun x => ∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j) ^ 2) (volume.restrict Ω) :=
  integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    (Lp.memLp (p.2 i j)).integrable_sq

private lemma regJ_hint_frob {d : ℕ} {Ω : Set (Space d)}
    (hbdd : Bornology.IsBounded Ω) (p : State d Ω) :
    Integrable (fun x => frobeniusNorm (rawGrad p x)) (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hbdd.measure_lt_top⟩
  have hmeas : AEStronglyMeasurable (fun x => frobeniusNorm (rawGrad p x)) (volume.restrict Ω) := by
    unfold frobeniusNorm
    refine Continuous.comp_aestronglyMeasurable Real.continuous_sqrt ?_
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
      Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
      ((Lp.memLp (p.2 i j)).aestronglyMeasurable).pow 2
  have hdom : Integrable (fun x => ∑ i : Fin d, ∑ j : Fin d, |(rawGrad p x i j)|) (volume.restrict Ω) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
      ((Lp.memLp (p.2 i j)).integrable one_le_two).abs
  refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (frobeniusNorm_nonneg _)]
  rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)]
  unfold frobeniusNorm
  apply Real.sqrt_le_sqrt
  calc
    ∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j) ^ 2
        = ∑ i : Fin d, ∑ j : Fin d, |rawGrad p x i j| ^ 2 := by simp only [sq_abs]
    _ ≤ ∑ i : Fin d, (∑ j : Fin d, |rawGrad p x i j|) ^ 2 :=
        Finset.sum_le_sum fun i _ =>
          sum_sq_le_sq_sum (Finset.univ : Finset (Fin d)) (fun j => |rawGrad p x i j|) fun j _ => abs_nonneg _
    _ ≤ (∑ i : Fin d, ∑ j : Fin d, |rawGrad p x i j|) ^ 2 :=
        sum_sq_le_sq_sum (Finset.univ : Finset (Fin d)) (fun k => ∑ j : Fin d, |rawGrad p x k j|) fun k _ =>
          Finset.sum_nonneg fun j _ => abs_nonneg _

private lemma regJ_hint_reg {d : ℕ} {Ω : Set (Space d)}
    (hbdd : Bornology.IsBounded Ω) (ε : ℝ) (hε : 0 < ε) (p : State d Ω) :
    Integrable (fun x => Real.sqrt ((frobeniusNorm (rawGrad p x)) ^ 2 + ε ^ 2)) (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hbdd.measure_lt_top⟩
  have hfrob := regJ_hint_frob hbdd p
  have hmeas : AEStronglyMeasurable
      (fun x => Real.sqrt ((frobeniusNorm (rawGrad p x)) ^ 2 + ε ^ 2)) (volume.restrict Ω) :=
    Continuous.comp_aestronglyMeasurable Real.continuous_sqrt
      ((hfrob.aestronglyMeasurable.pow 2).add aestronglyMeasurable_const)
  refine (hfrob.add (integrable_const ε)).mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt ((frobeniusNorm (rawGrad p x)) ^ 2 + ε ^ 2) ≤ frobeniusNorm (rawGrad p x) + ε
  have := frobeniusNorm_nonneg (rawGrad p x)
  nlinarith [Real.sq_sqrt (show 0 ≤ (frobeniusNorm (rawGrad p x)) ^ 2 + ε ^ 2 by positivity),
    Real.sqrt_nonneg ((frobeniusNorm (rawGrad p x)) ^ 2 + ε ^ 2)]

private lemma regJ_hint_lin {d : ℕ} {Ω : Set (Space d)}
    {f : Field d} (hf : ∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω)) (p : State d Ω) :
    Integrable (fun x => ∑ i : Fin d, f x i * rawField p x i) (volume.restrict Ω) :=
  integrable_finsetSum _ fun i _ => integrable_mul_of_memLp (hf i) (Lp.memLp (p.1 i))

private lemma state_grad_sum {d : ℕ} {Ω : Set (Space d)} (p : State d Ω) :
    (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j) ^ 2) =
    ∑ i : Fin d, ∑ j : Fin d, ‖p.2 i j‖ ^ 2 := by
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (Lp.memLp (p.2 i j)).integrable_sq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (Lp.memLp (p.2 i j)).integrable_sq]
  exact Finset.sum_congr rfl fun j _ => (lp_norm_sq_eq_integral (p.2 i j)).symm

private lemma state_field_sum {d : ℕ} {Ω : Set (Space d)} (p : State d Ω) :
    (∫ x in Ω, ∑ i : Fin d, (rawField p x i) ^ 2) = ∑ i : Fin d, ‖p.1 i‖ ^ 2 := by
  rw [integral_finsetSum _ fun i _ => (Lp.memLp (p.1 i)).integrable_sq]
  exact Finset.sum_congr rfl fun i _ => (lp_norm_sq_eq_integral (p.1 i)).symm

private lemma state_grad_sub_sum {d : ℕ} {Ω : Set (Space d)} (p q : State d Ω) :
    (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j - rawGrad q x i j) ^ 2) =
    ∑ i : Fin d, ∑ j : Fin d, ‖p.2 i j - q.2 i j‖ ^ 2 := by
  have hint : ∀ i j : Fin d,
      Integrable (fun x => (rawGrad p x i j - rawGrad q x i j) ^ 2) (volume.restrict Ω) := fun i j =>
    ((Lp.memLp (p.2 i j)).sub (Lp.memLp (q.2 i j))).integrable_sq
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  exact Finset.sum_congr rfl fun j _ => (lp_sub_norm_sq_eq_integral (p.2 i j) (q.2 i j)).symm

private lemma regJ_strong_convex {d : ℕ} {Ω : Set (Space d)}
    (hbdd : Bornology.IsBounded Ω) (g : ℝ) (hg : 0 ≤ g)
    (f : Field d) (hf : ∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω))
    (ε : ℝ) (hε : 0 < ε) (p q : State d Ω) :
    (1 / 8 : ℝ) * (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j - rawGrad q x i j) ^ 2) ≤
      (1 / 2 : ℝ) * regJ Ω g f ε p + (1 / 2 : ℝ) * regJ Ω g f ε q -
        regJ Ω g f ε ((1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q) := by
  set m : State d Ω := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • q
  have hm1 : ∀ i, (fun x => rawField m x i) =ᵐ[(volume.restrict Ω)]
      (fun x => (1 / 2 : ℝ) * rawField p x i + (1 / 2 : ℝ) * rawField q x i) := fun i => by
    filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • p.1 i) ((1 / 2 : ℝ) • q.1 i),
      Lp.coeFn_smul (1 / 2 : ℝ) (p.1 i), Lp.coeFn_smul (1 / 2 : ℝ) (q.1 i)] with x h1 h2 h3
    show ((1 / 2 : ℝ) • p.1 i + (1 / 2 : ℝ) • q.1 i : Lp ℝ 2 (volume.restrict Ω)) x = _
    rw [h1, Pi.add_apply, h2, h3]; rfl
  have hm2 : ∀ i j, (fun x => rawGrad m x i j) =ᵐ[(volume.restrict Ω)]
      (fun x => (1 / 2 : ℝ) * rawGrad p x i j + (1 / 2 : ℝ) * rawGrad q x i j) := fun i j => by
    filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • p.2 i j) ((1 / 2 : ℝ) • q.2 i j),
      Lp.coeFn_smul (1 / 2 : ℝ) (p.2 i j), Lp.coeFn_smul (1 / 2 : ℝ) (q.2 i j)] with x h1 h2 h3
    show ((1 / 2 : ℝ) • p.2 i j + (1 / 2 : ℝ) • q.2 i j : Lp ℝ 2 (volume.restrict Ω)) x = _
    rw [h1, Pi.add_apply, h2, h3]; rfl
  have hquad : (1 / 2 : ℝ) * (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad m x i j) ^ 2) =
      (1 / 4 : ℝ) * (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j) ^ 2) +
      (1 / 4 : ℝ) * (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad q x i j) ^ 2) -
      (1 / 8 : ℝ) * (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j - rawGrad q x i j) ^ 2) := by
    have hae : ∀ᵐ x ∂(volume.restrict Ω), ∀ i j : Fin d,
        rawGrad m x i j = (1 / 2 : ℝ) * rawGrad p x i j + (1 / 2 : ℝ) * rawGrad q x i j :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hm2 i j
    have h1 : (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad m x i j) ^ 2) =
        ∫ x in Ω, ((1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j) ^ 2) +
          (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, (rawGrad q x i j) ^ 2) -
          (1 / 4 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j - rawGrad q x i j) ^ 2)) := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      simp only [hx, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    have hint_p : Integrable (fun x => (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j) ^ 2) (volume.restrict Ω) :=
      (regJ_hint_sq p).const_mul _
    have hint_q : Integrable (fun x => (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (rawGrad q x i j) ^ 2) (volume.restrict Ω) :=
      (regJ_hint_sq q).const_mul _
    have hint_pq : Integrable (fun x =>
        (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j) ^ 2) +
        (1 / 2 : ℝ) * (∑ i : Fin d, ∑ j : Fin d, (rawGrad q x i j) ^ 2)) (volume.restrict Ω) :=
      hint_p.add hint_q
    have hint_sub : Integrable (fun x =>
        (1 / 4 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j - rawGrad q x i j) ^ 2) (volume.restrict Ω) :=
      (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        show Integrable (fun x => (rawGrad p x i j - rawGrad q x i j) ^ 2) (volume.restrict Ω) from
          ((Lp.memLp (p.2 i j)).sub (Lp.memLp (q.2 i j))).integrable_sq).const_mul _
    rw [h1, integral_sub hint_pq hint_sub, integral_add hint_p hint_q,
      integral_const_mul, integral_const_mul, integral_const_mul]
    ring
  have hreg : (∫ x in Ω, Real.sqrt ((frobeniusNorm (rawGrad m x)) ^ 2 + ε ^ 2)) ≤
      (1 / 2 : ℝ) * (∫ x in Ω, Real.sqrt ((frobeniusNorm (rawGrad p x)) ^ 2 + ε ^ 2)) +
      (1 / 2 : ℝ) * (∫ x in Ω, Real.sqrt ((frobeniusNorm (rawGrad q x)) ^ 2 + ε ^ 2)) := by
    have hrp := (regJ_hint_reg hbdd ε hε p).const_mul (1 / 2 : ℝ)
    have hrq := (regJ_hint_reg hbdd ε hε q).const_mul (1 / 2 : ℝ)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hrp hrq]
    refine integral_mono_ae (regJ_hint_reg hbdd ε hε m) (hrp.add hrq) ?_
    have hae : ∀ᵐ x ∂(volume.restrict Ω), ∀ i j : Fin d,
        rawGrad m x i j = (1 / 2 : ℝ) * rawGrad p x i j + (1 / 2 : ℝ) * rawGrad q x i j :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hm2 i j
    filter_upwards [hae] with x hx
    have hfn : rawGrad m x = fun i j => (1 / 2 : ℝ) * rawGrad p x i j + (1 / 2 : ℝ) * rawGrad q x i j := by
      ext i j; exact hx i j
    rw [hfn]; exact sqrt_frob_convex ε (rawGrad p x) (rawGrad q x)
  have hlin : (∫ x in Ω, ∑ i : Fin d, f x i * rawField m x i) =
      (1 / 2 : ℝ) * (∫ x in Ω, ∑ i : Fin d, f x i * rawField p x i) +
      (1 / 2 : ℝ) * (∫ x in Ω, ∑ i : Fin d, f x i * rawField q x i) := by
    have hae : ∀ᵐ x ∂(volume.restrict Ω), ∀ i : Fin d,
        rawField m x i = (1 / 2 : ℝ) * rawField p x i + (1 / 2 : ℝ) * rawField q x i :=
      ae_all_iff.mpr hm1
    have h1 : (∫ x in Ω, ∑ i : Fin d, f x i * rawField m x i) =
        ∫ x in Ω, ((1 / 2 : ℝ) * (∑ i : Fin d, f x i * rawField p x i) +
          (1 / 2 : ℝ) * (∑ i : Fin d, f x i * rawField q x i)) := by
      refine integral_congr_ae ?_
      filter_upwards [hae] with x hx
      simp only [hx, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1, integral_add ((regJ_hint_lin hf p).const_mul _) ((regJ_hint_lin hf q).const_mul _),
      integral_const_mul, integral_const_mul]
  have hg_reg : g * (∫ x in Ω, Real.sqrt ((frobeniusNorm (rawGrad m x)) ^ 2 + ε ^ 2)) ≤
      (1 / 2 : ℝ) * (g * (∫ x in Ω, Real.sqrt ((frobeniusNorm (rawGrad p x)) ^ 2 + ε ^ 2))) +
      (1 / 2 : ℝ) * (g * (∫ x in Ω, Real.sqrt ((frobeniusNorm (rawGrad q x)) ^ 2 + ε ^ 2))) := by
    have := mul_le_mul_of_nonneg_left hreg hg
    linarith
  dsimp only [regJ]
  linarith [hquad, hg_reg, hlin]

private lemma regJ_continuous {d : ℕ} {Ω : Set (Space d)}
    (hbdd : Bornology.IsBounded Ω) (g : ℝ)
    (f : Field d) (hf : ∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω))
    (ε : ℝ) (hε : 0 < ε) :
    Continuous (regJ Ω g f ε) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hbdd.measure_lt_top⟩
  let fLp : Fin d → Lp ℝ 2 (volume.restrict Ω) := fun i => (hf i).toLp _
  have h1 : Continuous (fun p : State d Ω =>
      (1 / 2 : ℝ) * (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j) ^ 2)) := by
    have heq : (fun p : State d Ω =>
        (1 / 2 : ℝ) * (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j) ^ 2)) =
        fun p => (1 / 2 : ℝ) * ∑ i : Fin d, ∑ j : Fin d, ‖p.2 i j‖ ^ 2 := by
      ext p; rw [state_grad_sum p]
    rw [heq]
    refine continuous_const.mul (continuous_finsetSum _ fun i _ =>
      continuous_finsetSum _ fun j _ => ?_)
    exact (((continuous_apply j).comp ((continuous_apply i).comp continuous_snd)).norm).pow 2
  have h2 : Continuous (fun p : State d Ω =>
      g * (∫ x in Ω, Real.sqrt ((frobeniusNorm (rawGrad p x)) ^ 2 + ε ^ 2))) := by
    refine continuous_const.mul ?_
    rw [Metric.continuous_iff]
    intro p δ hδ
    set volR := (volume Ω).toReal
    have hvol_nn : 0 ≤ volR := ENNReal.toReal_nonneg
    have hvol_fin : volume Ω ≠ ⊤ := hbdd.measure_lt_top.ne
    let M : ℝ := (Real.sqrt volR + 1) * (d : ℝ) + 1
    have hM : 0 < M := by positivity
    refine ⟨δ / M, div_pos hδ hM, fun q hdist => ?_⟩
    rw [Real.dist_eq]
    have hsub_int : (∫ x in Ω, Real.sqrt ((frobeniusNorm (rawGrad q x)) ^ 2 + ε ^ 2)) -
        (∫ x in Ω, Real.sqrt ((frobeniusNorm (rawGrad p x)) ^ 2 + ε ^ 2)) =
        ∫ x in Ω, (Real.sqrt ((frobeniusNorm (rawGrad q x)) ^ 2 + ε ^ 2) -
          Real.sqrt ((frobeniusNorm (rawGrad p x)) ^ 2 + ε ^ 2)) :=
      (integral_sub (regJ_hint_reg hbdd ε hε q) (regJ_hint_reg hbdd ε hε p)).symm
    rw [hsub_int]
    have hdiff_le : |∫ x in Ω, (Real.sqrt ((frobeniusNorm (rawGrad q x)) ^ 2 + ε ^ 2) -
          Real.sqrt ((frobeniusNorm (rawGrad p x)) ^ 2 + ε ^ 2))| ≤
        ∫ x in Ω, frobeniusNorm (fun i j => rawGrad q x i j - rawGrad p x i j) := by
      calc
        |∫ x in Ω, (Real.sqrt ((frobeniusNorm (rawGrad q x)) ^ 2 + ε ^ 2) -
            Real.sqrt ((frobeniusNorm (rawGrad p x)) ^ 2 + ε ^ 2))|
            ≤ ∫ x in Ω, |Real.sqrt ((frobeniusNorm (rawGrad q x)) ^ 2 + ε ^ 2) -
              Real.sqrt ((frobeniusNorm (rawGrad p x)) ^ 2 + ε ^ 2)| := abs_integral_le_integral_abs
        _ ≤ ∫ x in Ω, frobeniusNorm (fun i j => rawGrad q x i j - rawGrad p x i j) := by
            refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => abs_nonneg _) ?_
              (Filter.Eventually.of_forall fun x => sqrt_frob_lip ε (rawGrad q x) (rawGrad p x))
            have heq_f : (fun x => frobeniusNorm (fun i j => rawGrad q x i j - rawGrad p x i j)) =ᵐ[(volume.restrict Ω)]
                (fun x => frobeniusNorm (rawGrad (q - p) x)) := by
              have hae : ∀ᵐ x ∂(volume.restrict Ω), ∀ i j : Fin d,
                  rawGrad (q - p) x i j = rawGrad q x i j - rawGrad p x i j :=
                ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => Lp.coeFn_sub (q.2 i j) (p.2 i j)
              filter_upwards [hae] with x hx
              congr 1; ext i j; exact (hx i j).symm
            exact (regJ_hint_frob hbdd (q - p)).congr heq_f.symm
    have hcs : ∫ x in Ω, frobeniusNorm (fun i j => rawGrad q x i j - rawGrad p x i j) ≤
        Real.sqrt volR *
          Real.sqrt (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad q x i j - rawGrad p x i j) ^ 2) := by
      have hfrob_mem : MemLp (fun x => frobeniusNorm (fun i j => rawGrad q x i j - rawGrad p x i j)) 2 (volume.restrict Ω) := by
        have hae : (fun x => frobeniusNorm (fun i j => rawGrad q x i j - rawGrad p x i j)) =ᵐ[(volume.restrict Ω)]
            (fun x => frobeniusNorm (rawGrad (q - p) x)) := by
          have hae' : ∀ᵐ x ∂(volume.restrict Ω), ∀ i j : Fin d,
              rawGrad (q - p) x i j = rawGrad q x i j - rawGrad p x i j :=
            ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => Lp.coeFn_sub (q.2 i j) (p.2 i j)
          filter_upwards [hae'] with x hx
          congr 1; ext i j; exact (hx i j).symm
        have hsq_int : Integrable (fun x => (frobeniusNorm (rawGrad (q - p) x)) ^ 2) (volume.restrict Ω) := by
          simp_rw [frobeniusNorm_sq]; exact regJ_hint_sq (q - p)
        exact ((memLp_two_iff_integrable_sq (regJ_hint_frob hbdd (q - p)).aestronglyMeasurable).mpr hsq_int).ae_eq hae.symm
      have h1_mem : MemLp (fun _ : Space d => (1 : ℝ)) 2 (volume.restrict Ω) := memLp_const 1
      have hcs' := abs_integral_mul_le_lp (h1_mem.toLp _) (hfrob_mem.toLp _)
      have hL : (∫ x in Ω, (h1_mem.toLp _ : Space d → ℝ) x * (hfrob_mem.toLp _ : Space d → ℝ) x) =
          ∫ x in Ω, frobeniusNorm (fun i j => rawGrad q x i j - rawGrad p x i j) := by
        refine integral_congr_ae ?_
        filter_upwards [h1_mem.coeFn_toLp, hfrob_mem.coeFn_toLp] with x h1x h2x
        rw [h1x, h2x, one_mul]
      have h1norm : ‖h1_mem.toLp _‖ = Real.sqrt volR := by
        have hsq := memLp_to_norm_sq_eq_integral h1_mem
        simp only [one_pow, integral_const, smul_eq_mul, mul_one, Measure.real,
          Measure.restrict_apply_univ] at hsq
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      have h2norm : ‖hfrob_mem.toLp _‖ =
          Real.sqrt (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad q x i j - rawGrad p x i j) ^ 2) := by
        have hsq := memLp_to_norm_sq_eq_integral hfrob_mem
        simp_rw [frobeniusNorm_sq] at hsq
        rw [← Real.sqrt_sq (norm_nonneg _), hsq]
      rw [hL, h1norm, h2norm] at hcs'
      exact (le_abs_self _).trans hcs'
    have hqp_each : ∀ i j : Fin d, ‖q.2 i j - p.2 i j‖ < δ / M := fun i j => by
      have h1 : dist (q.2 i j) (p.2 i j) ≤ dist (q.2 i) (p.2 i) := dist_le_pi_dist (q.2 i) (p.2 i) j
      have h2 : dist (q.2 i) (p.2 i) ≤ dist q.2 p.2 := dist_le_pi_dist q.2 p.2 i
      have h3 : dist q.2 p.2 ≤ dist q p := le_max_right _ _
      rw [dist_eq_norm] at h1; linarith
    have hsum_le : Real.sqrt (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad q x i j - rawGrad p x i j) ^ 2) ≤
        (d : ℝ) * (δ / M) := by
      rw [state_grad_sub_sum]
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      calc
        ∑ i : Fin d, ∑ j : Fin d, ‖q.2 i j - p.2 i j‖ ^ 2
            ≤ ∑ _i : Fin d, ∑ _j : Fin d, (δ / M) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              exact sq_le_sq' (by linarith [norm_nonneg (q.2 i j - p.2 i j), div_pos hδ hM]) (hqp_each i j).le
        _ = ((d : ℝ) * (δ / M)) ^ 2 := by simp; ring
    have hfinal : Real.sqrt volR * ((d : ℝ) * (δ / M)) < δ := by
      have : Real.sqrt volR * (d : ℝ) < M := by dsimp [M]; nlinarith [Real.sqrt_nonneg volR]
      have h1 : Real.sqrt volR * ((d : ℝ) * (δ / M)) = (Real.sqrt volR * (d : ℝ)) / M * δ := by ring
      rw [h1]
      have hlt : (Real.sqrt volR * (d : ℝ)) / M < 1 := (div_lt_one hM).mpr this
      nlinarith
    calc
      |∫ x in Ω, (Real.sqrt ((frobeniusNorm (rawGrad q x)) ^ 2 + ε ^ 2) -
          Real.sqrt ((frobeniusNorm (rawGrad p x)) ^ 2 + ε ^ 2))|
          ≤ Real.sqrt volR *
            Real.sqrt (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad q x i j - rawGrad p x i j) ^ 2) :=
              hdiff_le.trans hcs
      _ ≤ Real.sqrt volR * ((d : ℝ) * (δ / M)) :=
            mul_le_mul_of_nonneg_left hsum_le (Real.sqrt_nonneg _)
      _ < δ := hfinal
  have h3 : Continuous (fun p : State d Ω =>
      ∫ x in Ω, ∑ i : Fin d, f x i * rawField p x i) := by
    have heq : (fun p : State d Ω => ∫ x in Ω, ∑ i : Fin d, f x i * rawField p x i) =
        fun p => ∑ i : Fin d, inner ℝ (fLp i) (p.1 i) := by
      ext p
      rw [integral_finsetSum _ fun i _ => integrable_mul_of_memLp (hf i) (Lp.memLp (p.1 i))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hf i).coeFn_toLp] with x hx
      dsimp only [fLp]
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hx, mul_comm]
    rw [heq]
    refine continuous_finsetSum _ fun i _ =>
      continuous_const.inner ((continuous_apply i).comp continuous_fst)
  exact (h1.add h2).sub h3

private lemma exists_regJ_minimizer {d : ℕ} {Ω : Set (Space d)}
    (hbdd : Bornology.IsBounded Ω) (g : ℝ) (hg : 0 ≤ g)
    (f : Field d) (hf : ∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω))
    (C_P : ℝ) (hCP : 0 ≤ C_P)
    (hPoincare : ∀ (v : Field d) (Dv : Gradient d),
      IsH1WithGradient Ω v Dv → HasZeroDivergenceAndNormalTrace Ω v →
      (∫ x in Ω, ∑ i : Fin d, (v x i) ^ 2) ≤ C_P * (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (Dv x i j) ^ 2))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p_star : State d Ω, Admissible Ω p_star ∧
      ∀ q : State d Ω, Admissible Ω q → regJ Ω g f ε p_star ≤ regJ Ω g f ε q := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hbdd.measure_lt_top⟩
  let fLp : Fin d → Lp ℝ 2 (volume.restrict Ω) := fun i => (hf i).toLp _
  set Nf : ℝ := ∑ i : Fin d, ‖fLp i‖
  have hlin_bound : ∀ p : State d Ω, Admissible Ω p →
      |∫ x in Ω, ∑ i : Fin d, f x i * rawField p x i| ≤
        Nf * Real.sqrt C_P * Real.sqrt (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j) ^ 2) := by
    intro p hp
    have hP := hPoincare (rawField p) (rawGrad p) hp.1 hp.2
    rw [state_field_sum p] at hP
    have hswap : (∫ x in Ω, ∑ i : Fin d, f x i * rawField p x i) =
        ∑ i : Fin d, ∫ x in Ω, (fLp i : Space d → ℝ) x * rawField p x i := by
      rw [integral_finsetSum _ fun i _ => integrable_mul_of_memLp (hf i) (Lp.memLp (p.1 i))]
      refine Finset.sum_congr rfl fun i _ => integral_congr_ae ?_
      filter_upwards [(hf i).coeFn_toLp] with x hx; rw [hx]
    rw [hswap]
    have hnorm_each : ∀ i : Fin d, ‖p.1 i‖ ≤
        Real.sqrt C_P * Real.sqrt (∫ x in Ω, ∑ i' : Fin d, ∑ j' : Fin d, (rawGrad p x i' j') ^ 2) := by
      intro i
      have hi : ‖p.1 i‖ ^ 2 ≤ ∑ k : Fin d, ‖p.1 k‖ ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg ‖p.1 k‖) (Finset.mem_univ i)
      have hsq : ‖p.1 i‖ ^ 2 ≤ C_P * (∫ x in Ω, ∑ i' : Fin d, ∑ j' : Fin d, (rawGrad p x i' j') ^ 2) :=
        hi.trans hP
      rw [← Real.sqrt_mul hCP]
      exact Real.le_sqrt_of_sq_le hsq
    calc
      |∑ i : Fin d, ∫ x in Ω, (fLp i : Space d → ℝ) x * rawField p x i|
          ≤ ∑ i : Fin d, |∫ x in Ω, (fLp i : Space d → ℝ) x * rawField p x i| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin d, ‖fLp i‖ * ‖p.1 i‖ :=
            Finset.sum_le_sum fun i _ => abs_integral_mul_le_lp (fLp i) (p.1 i)
      _ ≤ ∑ i : Fin d, ‖fLp i‖ *
            (Real.sqrt C_P * Real.sqrt (∫ x in Ω, ∑ i' : Fin d, ∑ j' : Fin d, (rawGrad p x i' j') ^ 2)) :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hnorm_each i) (norm_nonneg _)
      _ = Nf * Real.sqrt C_P * Real.sqrt (∫ x in Ω, ∑ i' : Fin d, ∑ j' : Fin d, (rawGrad p x i' j') ^ 2) := by
            rw [← Finset.sum_mul, mul_assoc]
  have hJ_lb : ∀ p : State d Ω, Admissible Ω p → -(Nf * Real.sqrt C_P) ^ 2 / 2 ≤ regJ Ω g f ε p := by
    intro p hp
    have hlb := hlin_bound p hp
    have hGnn : 0 ≤ ∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j) ^ 2 :=
      integral_nonneg fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hreg_nn : 0 ≤ g * ∫ x in Ω, Real.sqrt ((frobeniusNorm (rawGrad p x)) ^ 2 + ε ^ 2) :=
      mul_nonneg hg (integral_nonneg fun x => Real.sqrt_nonneg _)
    set R := Real.sqrt (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j) ^ 2)
    have hR2 : R ^ 2 = ∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j) ^ 2 :=
      Real.sq_sqrt hGnn
    have hlin_le : (∫ x in Ω, ∑ i : Fin d, f x i * rawField p x i) ≤ Nf * Real.sqrt C_P * R :=
      (le_abs_self _).trans hlb
    dsimp only [regJ]
    nlinarith [sq_nonneg (R - Nf * Real.sqrt C_P), hR2, hreg_nn, hlin_le]
  let S : Set ℝ := (regJ Ω g f ε) '' {p : State d Ω | Admissible Ω p}
  have hSne : S.Nonempty := ⟨regJ Ω g f ε 0, 0, admissible_zero, rfl⟩
  have hSbdd : BddBelow S := ⟨-(Nf * Real.sqrt C_P) ^ 2 / 2, by
    rintro _ ⟨p, hp, rfl⟩; exact hJ_lb p hp⟩
  let m₀ : ℝ := sInf S
  have hm₀_le : ∀ p : State d Ω, Admissible Ω p → m₀ ≤ regJ Ω g f ε p := fun p hp =>
    csInf_le hSbdd ⟨p, hp, rfl⟩
  have hseq_ex : ∀ k : ℕ, ∃ p : State d Ω, Admissible Ω p ∧ regJ Ω g f ε p < m₀ + 1 / ((k : ℝ) + 1) := by
    intro k
    have hlt : m₀ < m₀ + 1 / ((k : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 1) by positivity]
    obtain ⟨y, ⟨p, hp, rfl⟩, hy⟩ := exists_lt_of_csInf_lt hSne hlt
    exact ⟨p, hp, hy⟩
  choose pseq hpseq_adm hpseq_J using hseq_ex
  have hgrad_cauchy : ∀ i j : Fin d, CauchySeq (fun k => (pseq k).2 i j) := by
    intro i j
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (8 / (δ ^ 2))
    refine ⟨N, fun a ha b hb => ?_⟩
    rw [dist_eq_norm]
    have hmid_adm : Admissible Ω ((1 / 2 : ℝ) • pseq a + (1 / 2 : ℝ) • pseq b) :=
      admissible_add (admissible_smul (1 / 2) (hpseq_adm a)) (admissible_smul (1 / 2) (hpseq_adm b))
    have hsc := regJ_strong_convex hbdd g hg f hf ε hε (pseq a) (pseq b)
    have hm_le := hm₀_le _ hmid_adm
    have hJa := hpseq_J a
    have hJb := hpseq_J b
    have hga : 1 / ((a : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (N : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    have hgb : 1 / ((b : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (N : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      linarith
    have hNlt : 8 / ((N : ℝ) + 1) < δ ^ 2 := by
      have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hNpos]
      have h1 : 8 < (N : ℝ) * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hN
      nlinarith [sq_pos_of_pos hδ]
    have hsingle : ‖(pseq a).2 i j - (pseq b).2 i j‖ ^ 2 ≤
        ∫ x in Ω, ∑ i' : Fin d, ∑ j' : Fin d, (rawGrad (pseq a) x i' j' - rawGrad (pseq b) x i' j') ^ 2 := by
      rw [state_grad_sub_sum]
      exact (Finset.single_le_sum (f := fun j' => ‖(pseq a).2 i j' - (pseq b).2 i j'‖ ^ 2)
        (fun j' _ => sq_nonneg _) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (f := fun i' => ∑ j' : Fin d, ‖(pseq a).2 i' j' - (pseq b).2 i' j'‖ ^ 2)
          (fun i' _ => Finset.sum_nonneg fun j' _ => sq_nonneg _) (Finset.mem_univ i))
    have h8 : (8 : ℝ) * (1 / ((N : ℝ) + 1)) = 8 / ((N : ℝ) + 1) := by ring
    have hsq_lt : ‖(pseq a).2 i j - (pseq b).2 i j‖ ^ 2 < δ ^ 2 := by linarith
    nlinarith [norm_nonneg ((pseq a).2 i j - (pseq b).2 i j)]
  have hfield_cauchy : ∀ i : Fin d, CauchySeq (fun k => (pseq k).1 i) := by
    intro i
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    obtain ⟨N, hN⟩ := exists_nat_gt (8 * (C_P + 1) / (δ ^ 2))
    refine ⟨N, fun a ha b hb => ?_⟩
    rw [dist_eq_norm]
    have hsub_adm : Admissible Ω (pseq a - pseq b) := admissible_sub (hpseq_adm a) (hpseq_adm b)
    have hP := hPoincare (rawField (pseq a - pseq b)) (rawGrad (pseq a - pseq b)) hsub_adm.1 hsub_adm.2
    rw [state_field_sum, state_grad_sum] at hP
    have hmid_adm : Admissible Ω ((1 / 2 : ℝ) • pseq a + (1 / 2 : ℝ) • pseq b) :=
      admissible_add (admissible_smul (1 / 2) (hpseq_adm a)) (admissible_smul (1 / 2) (hpseq_adm b))
    have hsc := regJ_strong_convex hbdd g hg f hf ε hε (pseq a) (pseq b)
    rw [state_grad_sub_sum] at hsc
    have hm_le := hm₀_le _ hmid_adm
    have hJa := hpseq_J a
    have hJb := hpseq_J b
    have hga : 1 / ((a : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (N : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    have hgb : 1 / ((b : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      have : (N : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
      linarith
    have h8 : (8 : ℝ) * (1 / ((N : ℝ) + 1)) = 8 / ((N : ℝ) + 1) := by ring
    have hG_le : ∑ i' : Fin d, ∑ j' : Fin d, ‖(pseq a).2 i' j' - (pseq b).2 i' j'‖ ^ 2 <
        8 / ((N : ℝ) + 1) := by linarith
    have hsingle : ‖(pseq a).1 i - (pseq b).1 i‖ ^ 2 ≤ ∑ k : Fin d, ‖(pseq a - pseq b).1 k‖ ^ 2 :=
      Finset.single_le_sum (f := fun k => ‖(pseq a - pseq b).1 k‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have hNlt : C_P * (8 / ((N : ℝ) + 1)) < δ ^ 2 := by
      have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have h1 : 8 * (C_P + 1) < (N : ℝ) * δ ^ 2 := (div_lt_iff₀ (sq_pos_of_pos hδ)).mp hN
      have h2 : C_P * 8 < δ ^ 2 * ((N : ℝ) + 1) := by nlinarith [sq_pos_of_pos hδ]
      have h3 : C_P * (8 / ((N : ℝ) + 1)) = (C_P * 8) / ((N : ℝ) + 1) := by ring
      rw [h3, div_lt_iff₀ hNpos]; linarith
    have hsq_lt : ‖(pseq a).1 i - (pseq b).1 i‖ ^ 2 < δ ^ 2 := by
      have hsub_eq : ∑ i' : Fin d, ∑ j' : Fin d, ‖(pseq a - pseq b).2 i' j'‖ ^ 2 =
          ∑ i' : Fin d, ∑ j' : Fin d, ‖(pseq a).2 i' j' - (pseq b).2 i' j'‖ ^ 2 :=
        Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun j' _ => rfl
      rw [hsub_eq] at hP
      have hmul : C_P * (∑ i' : Fin d, ∑ j' : Fin d, ‖(pseq a).2 i' j' - (pseq b).2 i' j'‖ ^ 2) ≤
          C_P * (8 / ((N : ℝ) + 1)) := mul_le_mul_of_nonneg_left hG_le.le hCP
      linarith
    nlinarith [norm_nonneg ((pseq a).1 i - (pseq b).1 i)]
  have hlim1 : ∀ i : Fin d, ∃ u : Lp ℝ 2 (volume.restrict Ω), Tendsto (fun k => (pseq k).1 i) atTop (𝓝 u) :=
    fun i => cauchySeq_tendsto_of_complete (hfield_cauchy i)
  have hlim2 : ∀ i j : Fin d, ∃ w : Lp ℝ 2 (volume.restrict Ω), Tendsto (fun k => (pseq k).2 i j) atTop (𝓝 w) :=
    fun i j => cauchySeq_tendsto_of_complete (hgrad_cauchy i j)
  choose u_star hu_star using hlim1
  choose D_star hD_star using hlim2
  let p_star : State d Ω := (u_star, D_star)
  have hp_tendsto : Tendsto pseq atTop (𝓝 p_star) :=
    Tendsto.prodMk_nhds (tendsto_pi_nhds.mpr hu_star)
      (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hD_star i j)
  have hp_star_adm : Admissible Ω p_star := admissible_isClosed hpseq_adm hp_tendsto
  have hJ_cont : Continuous (regJ Ω g f ε) := regJ_continuous hbdd g f hf ε hε
  refine ⟨p_star, hp_star_adm, fun q hq => ?_⟩
  have hJlim : Tendsto (fun k => regJ Ω g f ε (pseq k)) atTop (𝓝 (regJ Ω g f ε p_star)) :=
    (hJ_cont.tendsto p_star).comp hp_tendsto
  have hupper : Tendsto (fun k : ℕ => m₀ + 1 / ((k : ℝ) + 1)) atTop (𝓝 (m₀ + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at hupper
  have hle_m₀ : regJ Ω g f ε p_star ≤ m₀ :=
    le_of_tendsto_of_tendsto hJlim hupper (Filter.Eventually.of_forall fun k => (hpseq_J k).le)
  exact hle_m₀.trans (hm₀_le q hq)

private lemma exists_regularized_of_poincare {d : ℕ} {Ω : Set (Space d)}
    (hbdd : Bornology.IsBounded Ω) (g : ℝ) (hg : 0 ≤ g)
    (f : Field d) (hf : ∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω))
    (C_P : ℝ) (hCP : 0 ≤ C_P)
    (hPoincare : ∀ (v : Field d) (Dv : Gradient d),
      IsH1WithGradient Ω v Dv → HasZeroDivergenceAndNormalTrace Ω v →
      (∫ x in Ω, ∑ i : Fin d, (v x i) ^ 2) ≤ C_P * (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (Dv x i j) ^ 2))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (uε : Field d) (Dε : Gradient d),
      IsH1WithGradient Ω uε Dε ∧ HasZeroDivergenceAndNormalTrace Ω uε ∧
      ∀ (v : Field d) (Dv : Gradient d),
        IsH1WithGradient Ω v Dv → HasZeroDivergenceAndNormalTrace Ω v →
        (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, Dε x i j * Dv x i j) +
          (∫ x in Ω, g * ((∑ i : Fin d, ∑ j : Fin d, Dε x i j * Dv x i j) /
            Real.sqrt ((frobeniusNorm (Dε x)) ^ 2 + ε ^ 2)))
          = ∫ x in Ω, ∑ i : Fin d, f x i * v x i := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hbdd.measure_lt_top⟩
  let J : State d Ω → ℝ := regJ Ω g f ε
  have hint_sq : ∀ p : State d Ω,
      Integrable (fun x => ∑ i : Fin d, ∑ j : Fin d, (rawGrad p x i j) ^ 2) (volume.restrict Ω) :=
    regJ_hint_sq
  have hint_frob : ∀ p : State d Ω,
      Integrable (fun x => frobeniusNorm (rawGrad p x)) (volume.restrict Ω) :=
    regJ_hint_frob hbdd
  have hint_reg : ∀ p : State d Ω,
      Integrable (fun x => Real.sqrt ((frobeniusNorm (rawGrad p x)) ^ 2 + ε ^ 2)) (volume.restrict Ω) :=
    regJ_hint_reg hbdd ε hε
  have hint_lin : ∀ p : State d Ω,
      Integrable (fun x => ∑ i : Fin d, f x i * rawField p x i) (volume.restrict Ω) :=
    regJ_hint_lin hf
  obtain ⟨p_star, hp_star_adm, hJ_min⟩ :=
    exists_regJ_minimizer hbdd g hg f hf C_P hCP hPoincare ε hε
  -- Step 5: Euler-Lagrange equation at p_star
  refine ⟨rawField p_star, rawGrad p_star, hp_star_adm.1, hp_star_adm.2, ?_⟩
  intro v Dv hv1 hv2
  obtain ⟨q, hq_adm, hq1, hq2⟩ := state_of_field hv1 hv2
  -- Define smooth directional objective phi(t) = J (p_star + t • q)
  let φ_dir : ℝ → ℝ := fun t =>
    (1 / 2 : ℝ) * (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad p_star x i j + t * rawGrad q x i j) ^ 2) +
    g * (∫ x in Ω, Real.sqrt ((frobeniusNorm (fun i j => rawGrad p_star x i j + t * rawGrad q x i j)) ^ 2 + ε ^ 2)) -
    (∫ x in Ω, ∑ i : Fin d, f x i * (rawField p_star x i + t * rawField q x i))
  have hφ_eq_J : ∀ t : ℝ, φ_dir t = J (p_star + t • q) := by
    intro t
    have h1 : ∀ i, (fun x => rawField (p_star + t • q) x i) =ᵐ[(volume.restrict Ω)]
        (fun x => rawField p_star x i + t * rawField q x i) := fun i => by
      filter_upwards [Lp.coeFn_add (p_star.1 i) (t • q.1 i), Lp.coeFn_smul t (q.1 i)] with x ha hs
      show (p_star.1 i + t • q.1 i : Lp ℝ 2 (volume.restrict Ω)) x = _
      rw [ha, Pi.add_apply, hs]; rfl
    have h2 : ∀ i j, (fun x => rawGrad (p_star + t • q) x i j) =ᵐ[(volume.restrict Ω)]
        (fun x => rawGrad p_star x i j + t * rawGrad q x i j) := fun i j => by
      filter_upwards [Lp.coeFn_add (p_star.2 i j) (t • q.2 i j), Lp.coeFn_smul t (q.2 i j)] with x ha hs
      show (p_star.2 i j + t • q.2 i j : Lp ℝ 2 (volume.restrict Ω)) x = _
      rw [ha, Pi.add_apply, hs]; rfl
    have hae1 : ∀ᵐ x ∂(volume.restrict Ω), ∀ i : Fin d, rawField (p_star + t • q) x i = rawField p_star x i + t * rawField q x i :=
      ae_all_iff.mpr h1
    have hae2 : ∀ᵐ x ∂(volume.restrict Ω), ∀ i j : Fin d, rawGrad (p_star + t • q) x i j = rawGrad p_star x i j + t * rawGrad q x i j :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => h2 i j
    dsimp only [φ_dir, J]
    congr 1
    · congr 1
      · congr 1; refine integral_congr_ae ?_
        filter_upwards [hae2] with x hx
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hx i j]
      · congr 1; refine integral_congr_ae ?_
        filter_upwards [hae2] with x hx
        have hfn : (fun i j => rawGrad p_star x i j + t * rawGrad q x i j) = rawGrad (p_star + t • q) x := by
          ext i j; exact (hx i j).symm
        rw [hfn]
    · refine integral_congr_ae ?_
      filter_upwards [hae1] with x hx
      refine Finset.sum_congr rfl fun i _ => by rw [hx i]
  have hφ_min : IsLocalMin φ_dir 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    rw [hφ_eq_J 0, hφ_eq_J t]
    have h0 : p_star + (0 : ℝ) • q = p_star := by simp
    rw [h0]
    exact hJ_min _ (admissible_add hp_star_adm (admissible_smul t hq_adm))
  -- Derivative of quadratic part
  have hd_quad : HasDerivAt
      (fun t : ℝ => (1 / 2 : ℝ) * (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d,
        (rawGrad p_star x i j + t * rawGrad q x i j) ^ 2))
      (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j) 0 := by
    have hpoly : (fun t : ℝ => (1 / 2 : ℝ) * (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d,
        (rawGrad p_star x i j + t * rawGrad q x i j) ^ 2)) =
        fun t : ℝ => (1 / 2 : ℝ) * (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad p_star x i j) ^ 2) +
          t * (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j) +
          (1 / 2 : ℝ) * t ^ 2 * (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad q x i j) ^ 2) := by
      ext t
      have hint_cross : Integrable (fun x => ∑ i : Fin d, ∑ j : Fin d,
          rawGrad p_star x i j * rawGrad q x i j) (volume.restrict Ω) :=
        integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
          integrable_mul_of_memLp (Lp.memLp (p_star.2 i j)) (Lp.memLp (q.2 i j))
      have hexp : (fun x => ∑ i : Fin d, ∑ j : Fin d, (rawGrad p_star x i j + t * rawGrad q x i j) ^ 2) =
          (fun x => (∑ i : Fin d, ∑ j : Fin d, (rawGrad p_star x i j) ^ 2) +
            (2 * t) * (∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j) +
            (t ^ 2) * (∑ i : Fin d, ∑ j : Fin d, (rawGrad q x i j) ^ 2)) := by
        ext x; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        refine Finset.sum_congr rfl fun j _ => by ring
      have hint_12 : Integrable (fun x =>
          (∑ i : Fin d, ∑ j : Fin d, (rawGrad p_star x i j) ^ 2) +
          (2 * t) * (∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j)) (volume.restrict Ω) :=
        (hint_sq p_star).add (hint_cross.const_mul _)
      rw [hexp, integral_add hint_12 ((hint_sq q).const_mul _),
        integral_add (hint_sq p_star) (hint_cross.const_mul _), integral_const_mul, integral_const_mul]
      ring
    rw [hpoly]
    have hd := ((hasDerivAt_const (0 : ℝ)
      ((1 / 2 : ℝ) * ∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad p_star x i j) ^ 2)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).mul_const
        (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j))).fun_add
      (((hasDerivAt_pow 2 (0 : ℝ)).const_mul (1 / 2 : ℝ)).mul_const
        (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad q x i j) ^ 2))
    have hval : ((0 + 1 * ∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j) +
        (1 / 2 : ℝ) * (((2 : ℕ) : ℝ) * (0 : ℝ) ^ (2 - 1)) *
          ∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (rawGrad q x i j) ^ 2) =
        ∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j := by
      norm_num
    rw [hval] at hd
    exact hd
  -- Derivative of linear part
  have hd_lin : HasDerivAt
      (fun t : ℝ => ∫ x in Ω, ∑ i : Fin d, f x i * (rawField p_star x i + t * rawField q x i))
      (∫ x in Ω, ∑ i : Fin d, f x i * rawField q x i) 0 := by
    have hpoly : (fun t : ℝ => ∫ x in Ω, ∑ i : Fin d, f x i * (rawField p_star x i + t * rawField q x i)) =
        fun t : ℝ => (∫ x in Ω, ∑ i : Fin d, f x i * rawField p_star x i) +
          t * (∫ x in Ω, ∑ i : Fin d, f x i * rawField q x i) := by
      ext t
      have hexp : (fun x => ∑ i : Fin d, f x i * (rawField p_star x i + t * rawField q x i)) =
          (fun x => (∑ i : Fin d, f x i * rawField p_star x i) +
            t * (∑ i : Fin d, f x i * rawField q x i)) := by
        ext x; simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, integral_add (hint_lin p_star) ((hint_lin q).const_mul _), integral_const_mul]
    rw [hpoly]
    simpa using (hasDerivAt_const (0 : ℝ) (∫ x in Ω, ∑ i : Fin d, f x i * rawField p_star x i)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).mul_const (∫ x in Ω, ∑ i : Fin d, f x i * rawField q x i))
  -- Derivative of regularized sqrt part via DCT
  have hd_reg : HasDerivAt
      (fun t : ℝ => ∫ x in Ω, Real.sqrt ((frobeniusNorm (fun i j => rawGrad p_star x i j + t * rawGrad q x i j)) ^ 2 + ε ^ 2))
      (∫ x in Ω, (∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j) /
        Real.sqrt ((frobeniusNorm (rawGrad p_star x)) ^ 2 + ε ^ 2)) 0 := by
    let F : ℝ → Space d → ℝ := fun t x =>
      Real.sqrt ((frobeniusNorm (fun i j => rawGrad p_star x i j + t * rawGrad q x i j)) ^ 2 + ε ^ 2)
    let F' : ℝ → Space d → ℝ := fun t x =>
      (∑ i : Fin d, ∑ j : Fin d, (rawGrad p_star x i j + t * rawGrad q x i j) * rawGrad q x i j) /
        Real.sqrt ((frobeniusNorm (fun i j => rawGrad p_star x i j + t * rawGrad q x i j)) ^ 2 + ε ^ 2)
    have hderiv_pt : ∀ (x : Space d) (t : ℝ), HasDerivAt (fun s => F s x) (F' t x) t := by
      intro x t
      let g_in : ℝ → ℝ := fun s =>
        (∑ i : Fin d, ∑ j : Fin d, (rawGrad p_star x i j + s * rawGrad q x i j) ^ 2) + ε ^ 2
      have hFeq : (fun s => F s x) = fun s => Real.sqrt (g_in s) := by
        ext s; dsimp [F, g_in]; rw [frobeniusNorm_sq]
      rw [hFeq]
      have hg_deriv : HasDerivAt g_in
          (2 * ∑ i : Fin d, ∑ j : Fin d, (rawGrad p_star x i j + t * rawGrad q x i j) * rawGrad q x i j) t := by
        have hsum_d : HasDerivAt
            (fun s => ∑ i : Fin d, ∑ j : Fin d, (rawGrad p_star x i j + s * rawGrad q x i j) ^ 2)
            (∑ i : Fin d, ∑ j : Fin d, 2 * (rawGrad p_star x i j + t * rawGrad q x i j) * rawGrad q x i j) t := by
          refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => ?_
          have hlin_d : HasDerivAt (fun s => rawGrad p_star x i j + s * rawGrad q x i j) (rawGrad q x i j) t := by
            simpa using (hasDerivAt_const t (rawGrad p_star x i j)).fun_add
              ((hasDerivAt_id t).mul_const (rawGrad q x i j))
          have hpow : HasDerivAt (fun s => (rawGrad p_star x i j + s * rawGrad q x i j) ^ 2)
              (((2 : ℕ) : ℝ) * (rawGrad p_star x i j + t * rawGrad q x i j) ^ (2 - 1) * rawGrad q x i j) t :=
            hlin_d.pow 2
          have hval : ((2 : ℕ) : ℝ) * (rawGrad p_star x i j + t * rawGrad q x i j) ^ (2 - 1) * rawGrad q x i j =
              2 * (rawGrad p_star x i j + t * rawGrad q x i j) * rawGrad q x i j := by
            norm_num
          rw [hval] at hpow
          exact hpow
        have hsum_d' : HasDerivAt g_in
            (∑ i : Fin d, ∑ j : Fin d, 2 * (rawGrad p_star x i j + t * rawGrad q x i j) * rawGrad q x i j) t := by
          simpa [g_in] using hsum_d.fun_add (hasDerivAt_const t (ε ^ 2))
        convert hsum_d' using 1
        simp only [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hg_pos : g_in t ≠ 0 := by
        have : 0 < g_in t := by
          dsimp [g_in]
          have : 0 ≤ ∑ i : Fin d, ∑ j : Fin d, (rawGrad p_star x i j + t * rawGrad q x i j) ^ 2 :=
            Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
          positivity
        exact this.ne'
      have hsq := hg_deriv.sqrt hg_pos
      convert hsq using 1
      dsimp [F', g_in]
      rw [frobeniusNorm_sq]
      field_simp
    have hbound : ∀ (x : Space d) (t : ℝ), ‖F' t x‖ ≤ frobeniusNorm (rawGrad q x) := by
      intro x t
      dsimp only [F']
      set A : Fin d → Fin d → ℝ := fun i j => rawGrad p_star x i j + t * rawGrad q x i j
      have hpos : 0 < Real.sqrt ((frobeniusNorm A) ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
      have hcs := frob_inner_le_mul A (rawGrad q x)
      have hle : frobeniusNorm A ≤ Real.sqrt ((frobeniusNorm A) ^ 2 + ε ^ 2) := by
        nlinarith [frobeniusNorm_nonneg A, Real.sqrt_nonneg ((frobeniusNorm A) ^ 2 + ε ^ 2),
          Real.sq_sqrt (show 0 ≤ (frobeniusNorm A) ^ 2 + ε ^ 2 by positivity)]
      rw [div_le_iff₀ hpos, mul_comm]
      exact hcs.trans (mul_le_mul_of_nonneg_right hle (frobeniusNorm_nonneg _))
    have hmeasF : ∀ t : ℝ, AEStronglyMeasurable (F t) (volume.restrict Ω) := fun t => by
      dsimp [F]
      refine Continuous.comp_aestronglyMeasurable Real.continuous_sqrt ?_
      simp_rw [frobeniusNorm_sq]
      refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_).add aestronglyMeasurable_const
      exact (((Lp.memLp (p_star.2 i j)).aestronglyMeasurable).add
        (((Lp.memLp (q.2 i j)).aestronglyMeasurable).const_mul t)).pow 2
    have hmeasF' : AEStronglyMeasurable (F' 0) (volume.restrict Ω) := by
      have hnum : AEStronglyMeasurable
          (fun x => ∑ i : Fin d, ∑ j : Fin d, (rawGrad p_star x i j + 0 * rawGrad q x i j) * rawGrad q x i j) (volume.restrict Ω) :=
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => by
            simp only [zero_mul, add_zero]
            exact ((Lp.memLp (p_star.2 i j)).aestronglyMeasurable).mul (Lp.memLp (q.2 i j)).aestronglyMeasurable
      have hinv_cont : Continuous (fun y : ℝ => (Real.sqrt (y ^ 2 + ε ^ 2))⁻¹) :=
        (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).inv₀ fun y =>
          (Real.sqrt_pos.mpr (show 0 < y ^ 2 + ε ^ 2 by positivity)).ne'
      have hden_inv : AEStronglyMeasurable
          (fun x => (Real.sqrt ((frobeniusNorm (fun i j => rawGrad p_star x i j + 0 * rawGrad q x i j)) ^ 2 + ε ^ 2))⁻¹)
          (volume.restrict Ω) := by
        have heq : (fun x => (Real.sqrt ((frobeniusNorm (fun i j => rawGrad p_star x i j + 0 * rawGrad q x i j)) ^ 2 + ε ^ 2))⁻¹) =
            fun x => (Real.sqrt ((frobeniusNorm (rawGrad p_star x)) ^ 2 + ε ^ 2))⁻¹ := by
          ext x
          have hfn : (fun i j => rawGrad p_star x i j + 0 * rawGrad q x i j) = rawGrad p_star x := by
            ext i j; simp
          rw [hfn]
        rw [heq]
        exact hinv_cont.comp_aestronglyMeasurable (hint_frob p_star).aestronglyMeasurable
      have hdiv_eq : F' 0 = fun x =>
          (∑ i : Fin d, ∑ j : Fin d, (rawGrad p_star x i j + 0 * rawGrad q x i j) * rawGrad q x i j) *
          (Real.sqrt ((frobeniusNorm (fun i j => rawGrad p_star x i j + 0 * rawGrad q x i j)) ^ 2 + ε ^ 2))⁻¹ := by
        ext x; dsimp [F']; rw [div_eq_mul_inv]
      rw [hdiv_eq]
      exact hnum.mul hden_inv
    have hF0_int : Integrable (F 0) (volume.restrict Ω) := by
      have heq : F 0 = fun x => Real.sqrt ((frobeniusNorm (rawGrad p_star x)) ^ 2 + ε ^ 2) := by
        ext x; dsimp [F]
        have hfn : (fun i j => rawGrad p_star x i j + 0 * rawGrad q x i j) = rawGrad p_star x := by
          ext i j; simp
        rw [hfn]
      rw [heq]; exact hint_reg p_star
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (-1 : ℝ) 1)
      (Ioo_mem_nhds (by norm_num) (by norm_num))
      (Filter.Eventually.of_forall hmeasF) hF0_int hmeasF'
      (Filter.Eventually.of_forall fun x t _ => hbound x t) (hint_frob q)
      (Filter.Eventually.of_forall fun x t _ => hderiv_pt x t)).2
    have hval_eq : (∫ x in Ω, F' 0 x) =
        ∫ x in Ω, (∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j) /
          Real.sqrt ((frobeniusNorm (rawGrad p_star x)) ^ 2 + ε ^ 2) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      dsimp [F']
      have hfn : (fun i j => rawGrad p_star x i j + 0 * rawGrad q x i j) = rawGrad p_star x := by
        ext i j; simp
      rw [hfn]
      simp only [zero_mul, add_zero]
    rw [hval_eq] at hd
    exact hd
  have hd_total : HasDerivAt φ_dir
      ((∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j) +
        g * (∫ x in Ω, (∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j) /
          Real.sqrt ((frobeniusNorm (rawGrad p_star x)) ^ 2 + ε ^ 2)) -
        (∫ x in Ω, ∑ i : Fin d, f x i * rawField q x i)) 0 :=
    (hd_quad.add (hd_reg.const_mul g)).sub hd_lin
  have hzero : (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j) +
        g * (∫ x in Ω, (∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j) /
          Real.sqrt ((frobeniusNorm (rawGrad p_star x)) ^ 2 + ε ^ 2)) -
        (∫ x in Ω, ∑ i : Fin d, f x i * rawField q x i) = 0 := by
    have hmin_all : ∀ t : ℝ, φ_dir 0 ≤ φ_dir t := fun t => by
      rw [hφ_eq_J 0, hφ_eq_J t]
      have h0 : p_star + (0 : ℝ) • q = p_star := by simp
      rw [h0]
      exact hJ_min _ (admissible_add hp_star_adm (admissible_smul t hq_adm))
    have hslope : Tendsto (fun t : ℝ => t⁻¹ * (φ_dir t - φ_dir 0)) (𝓝[≠] 0)
        (𝓝 ((∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j) +
          g * (∫ x in Ω, (∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j) /
            Real.sqrt ((frobeniusNorm (rawGrad p_star x)) ^ 2 + ε ^ 2)) -
          (∫ x in Ω, ∑ i : Fin d, f x i * rawField q x i))) := by
      simpa [slope_def_field, smul_eq_mul, sub_zero, div_eq_inv_mul] using hd_total.tendsto_slope_zero
    have hge : 0 ≤ (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j) +
        g * (∫ x in Ω, (∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j) /
          Real.sqrt ((frobeniusNorm (rawGrad p_star x)) ^ 2 + ε ^ 2)) -
        (∫ x in Ω, ∑ i : Fin d, f x i * rawField q x i) := by
      have ht : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          (Filter.Eventually.of_forall fun n => (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity).ne')
      exact ge_of_tendsto (hslope.comp ht) (Filter.Eventually.of_forall fun n =>
        mul_nonneg (by positivity) (sub_nonneg.mpr (hmin_all _)))
    have hle : (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j) +
        g * (∫ x in Ω, (∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j) /
          Real.sqrt ((frobeniusNorm (rawGrad p_star x)) ^ 2 + ε ^ 2)) -
        (∫ x in Ω, ∑ i : Fin d, f x i * rawField q x i) ≤ 0 := by
      have ht : Tendsto (fun n : ℕ => -((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg)
          (Filter.Eventually.of_forall fun n => neg_ne_zero.mpr (show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity).ne')
      exact le_of_tendsto (hslope.comp ht) (Filter.Eventually.of_forall fun n =>
        mul_nonpos_of_nonpos_of_nonneg
          (inv_nonpos.mpr (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]))
          (sub_nonneg.mpr (hmin_all _)))
    linarith
  -- Transfer from q back to (v, Dv) using hq1, hq2
  have hae1 : ∀ᵐ x ∂(volume.restrict Ω), ∀ i : Fin d, rawField q x i = v x i := ae_all_iff.mpr hq1
  have hae2 : ∀ᵐ x ∂(volume.restrict Ω), ∀ i j : Fin d, rawGrad q x i j = Dv x i j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => hq2 i j
  have hT1 : (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j) =
      ∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * Dv x i j := by
    refine integral_congr_ae ?_; filter_upwards [hae2] with x hx
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hx i j]
  have hT2 : g * (∫ x in Ω, (∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * rawGrad q x i j) /
        Real.sqrt ((frobeniusNorm (rawGrad p_star x)) ^ 2 + ε ^ 2)) =
      ∫ x in Ω, g * ((∑ i : Fin d, ∑ j : Fin d, rawGrad p_star x i j * Dv x i j) /
        Real.sqrt ((frobeniusNorm (rawGrad p_star x)) ^ 2 + ε ^ 2)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_; filter_upwards [hae2] with x hx
    congr 2; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hx i j]
  have hT3 : (∫ x in Ω, ∑ i : Fin d, f x i * rawField q x i) =
      ∫ x in Ω, ∑ i : Fin d, f x i * v x i := by
    refine integral_congr_ae ?_; filter_upwards [hae1] with x hx
    refine Finset.sum_congr rfl fun i _ => by rw [hx i]
  linarith [hzero, hT1, hT2, hT3]

private lemma h3_of_poincare {d : ℕ} {Ω : Set (Space d)}
    (hbdd : Bornology.IsBounded Ω) (g : ℝ) (hg : 0 ≤ g)
    (f u : Field d) (D : Gradient d)
    (hf : ∀ i, MemLp (fun x => f x i) 2 (volume.restrict Ω))
    (hsol : SolvesStationaryInequality Ω g f u D)
    (C_P : ℝ) (hCP : 0 ≤ C_P)
    (hPoincare : ∀ (v : Field d) (Dv : Gradient d),
      IsH1WithGradient Ω v Dv → HasZeroDivergenceAndNormalTrace Ω v →
      (∫ x in Ω, ∑ i : Fin d, (v x i) ^ 2) ≤ C_P * (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (Dv x i j) ^ 2)) :
    ∃ (uε : ℕ → Field d) (Dε : ℕ → Gradient d),
      (∀ n : ℕ,
        IsH1WithGradient Ω (uε n) (Dε n) ∧ HasZeroDivergenceAndNormalTrace Ω (uε n) ∧
          ∀ (v : Field d) (Dv : Gradient d),
            IsH1WithGradient Ω v Dv → HasZeroDivergenceAndNormalTrace Ω v →
            (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, Dε n x i j * Dv x i j) +
              (∫ x in Ω, g * ((∑ i : Fin d, ∑ j : Fin d, Dε n x i j * Dv x i j) /
                Real.sqrt ((frobeniusNorm (Dε n x)) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)))
              = ∫ x in Ω, ∑ i : Fin d, f x i * v x i) ∧
      Tendsto (fun n => ∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (Dε n x i j - D x i j) ^ 2)
        atTop (𝓝 0) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hbdd.measure_lt_top⟩
  have hex : ∀ n : ℕ, ∃ (uε : Field d) (Dε : Gradient d),
      IsH1WithGradient Ω uε Dε ∧ HasZeroDivergenceAndNormalTrace Ω uε ∧
      ∀ (v : Field d) (Dv : Gradient d),
        IsH1WithGradient Ω v Dv → HasZeroDivergenceAndNormalTrace Ω v →
        (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, Dε x i j * Dv x i j) +
          (∫ x in Ω, g * ((∑ i : Fin d, ∑ j : Fin d, Dε x i j * Dv x i j) /
            Real.sqrt ((frobeniusNorm (Dε x)) ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2)))
          = ∫ x in Ω, ∑ i : Fin d, f x i * v x i := fun n =>
    exists_regularized_of_poincare hbdd g hg f hf C_P hCP hPoincare (1 / ((n : ℝ) + 1)) (by positivity)
  choose uε Dε huε_H1 huε_div huε_eq using hex
  refine ⟨uε, Dε, fun n => ⟨huε_H1 n, huε_div n, huε_eq n⟩, ?_⟩
  -- Strong convergence: 0 ≤ ∫ |Dε n - D|^2 ≤ g * vol(Ω) * (1 / (n + 1))
  have hbound : ∀ n : ℕ,
      0 ≤ (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (Dε n x i j - D x i j) ^ 2) ∧
      (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (Dε n x i j - D x i j) ^ 2) ≤
        g * (volume Ω).toReal * (1 / ((n : ℝ) + 1)) := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    constructor
    · exact integral_nonneg fun x => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    · -- Test SolvesStationaryInequality at (uε n, Dε n)
      have hineq := hsol.2.2 (uε n) (Dε n) (huε_H1 n) (huε_div n)
      -- Test regularized equation at (uε n - u, Dε n - D)
      obtain ⟨pε, hpε_adm, hpε1, hpε2⟩ := state_of_field (huε_H1 n) (huε_div n)
      obtain ⟨pu, hpu_adm, hpu1, hpu2⟩ := state_of_field hsol.1 hsol.2.1
      have hdiff_adm := admissible_sub hpε_adm hpu_adm
      have hdiff_H1 : IsH1WithGradient Ω (fun x i => uε n x i - u x i) (fun x i j => Dε n x i j - D x i j) := by
        refine isH1_congr_ae (fun i => ?_) (fun i j => ?_) hdiff_adm.1
        · filter_upwards [Lp.coeFn_sub (pε.1 i) (pu.1 i), hpε1 i, hpu1 i] with x h1 h2 h3
          show (pε.1 i - pu.1 i : Lp ℝ 2 (volume.restrict Ω)) x = _; rw [h1, Pi.sub_apply]; exact congrArg₂ (· - ·) h2 h3
        · filter_upwards [Lp.coeFn_sub (pε.2 i j) (pu.2 i j), hpε2 i j, hpu2 i j] with x h1 h2 h3
          show (pε.2 i j - pu.2 i j : Lp ℝ 2 (volume.restrict Ω)) x = _; rw [h1, Pi.sub_apply]; exact congrArg₂ (· - ·) h2 h3
      have hdiff_div : HasZeroDivergenceAndNormalTrace Ω (fun x i => uε n x i - u x i) := by
        refine divFree_congr_ae (fun i => ?_) hdiff_adm.2
        filter_upwards [Lp.coeFn_sub (pε.1 i) (pu.1 i), hpε1 i, hpu1 i] with x h1 h2 h3
        show (pε.1 i - pu.1 i : Lp ℝ 2 (volume.restrict Ω)) x = _; rw [h1, Pi.sub_apply]; exact congrArg₂ (· - ·) h2 h3
      have heq := huε_eq n (fun x i => uε n x i - u x i) (fun x i j => Dε n x i j - D x i j) hdiff_H1 hdiff_div
      have hsub_quad :
          (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (Dε n x i j - D x i j) ^ 2) =
          (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, Dε n x i j * (Dε n x i j - D x i j)) -
          (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, D x i j * (Dε n x i j - D x i j)) := by
        have hint1 : Integrable (fun x => ∑ i : Fin d, ∑ j : Fin d, Dε n x i j * (Dε n x i j - D x i j)) (volume.restrict Ω) :=
          integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
            integrable_mul_of_memLp ((huε_H1 n).2 i j).1 (hdiff_H1.2 i j).1
        have hint2 : Integrable (fun x => ∑ i : Fin d, ∑ j : Fin d, D x i j * (Dε n x i j - D x i j)) (volume.restrict Ω) :=
          integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
            integrable_mul_of_memLp (hsol.1.2 i j).1 (hdiff_H1.2 i j).1
        rw [← integral_sub hint1 hint2]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
        dsimp only [Pi.sub_apply]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hcomb : (∫ x in Ω, ∑ i : Fin d, ∑ j : Fin d, (Dε n x i j - D x i j) ^ 2) ≤
          (∫ x in Ω, g * (frobeniusNorm (Dε n x) - frobeniusNorm (D x))) -
          (∫ x in Ω, g * ((∑ i : Fin d, ∑ j : Fin d, Dε n x i j * (Dε n x i j - D x i j)) /
            Real.sqrt ((frobeniusNorm (Dε n x)) ^ 2 + ε ^ 2))) := by
        linarith [hineq, heq, hsub_quad]
      -- Integrability of both RHS terms
      have hint_frob_gen : ∀ G : Gradient d, (∀ i j, MemLp (fun x => G x i j) 2 (volume.restrict Ω)) →
          Integrable (fun x => frobeniusNorm (G x)) (volume.restrict Ω) := fun G hG => by
        have hmeas : AEStronglyMeasurable (fun x => frobeniusNorm (G x)) (volume.restrict Ω) := by
          unfold frobeniusNorm
          exact Continuous.comp_aestronglyMeasurable Real.continuous_sqrt
            (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
              Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => (hG i j).aestronglyMeasurable.pow 2)
        have hdom : Integrable (fun x => ∑ i : Fin d, ∑ j : Fin d, |G x i j|) (volume.restrict Ω) :=
          integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
            ((hG i j).integrable one_le_two).abs
        refine hdom.mono' hmeas (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_of_nonneg (frobeniusNorm_nonneg _)]
        rw [← Real.sqrt_sq (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _)]
        unfold frobeniusNorm; apply Real.sqrt_le_sqrt
        calc
          ∑ i : Fin d, ∑ j : Fin d, (G x i j) ^ 2
              = ∑ i : Fin d, ∑ j : Fin d, |G x i j| ^ 2 := by simp only [sq_abs]
          _ ≤ ∑ i : Fin d, (∑ j : Fin d, |G x i j|) ^ 2 :=
              Finset.sum_le_sum fun i _ =>
                sum_sq_le_sq_sum (Finset.univ : Finset (Fin d)) (fun j => |G x i j|) fun j _ => abs_nonneg _
          _ ≤ (∑ i : Fin d, ∑ j : Fin d, |G x i j|) ^ 2 :=
              sum_sq_le_sq_sum (Finset.univ : Finset (Fin d)) (fun k => ∑ j : Fin d, |G x k j|) fun k _ =>
                Finset.sum_nonneg fun j _ => abs_nonneg _
      have hint_term1 : Integrable (fun x => g * (frobeniusNorm (Dε n x) - frobeniusNorm (D x))) (volume.restrict Ω) :=
        ((hint_frob_gen (Dε n) fun i j => ((huε_H1 n).2 i j).1).sub
          (hint_frob_gen D fun i j => (hsol.1.2 i j).1)).const_mul g
      have hint_term2 : Integrable (fun x => g * ((∑ i : Fin d, ∑ j : Fin d, Dε n x i j * (Dε n x i j - D x i j)) /
          Real.sqrt ((frobeniusNorm (Dε n x)) ^ 2 + ε ^ 2))) (volume.restrict Ω) := by
        have hnum_m : AEStronglyMeasurable
            (fun x => ∑ i : Fin d, ∑ j : Fin d, Dε n x i j * (Dε n x i j - D x i j)) (volume.restrict Ω) :=
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
            ((huε_H1 n).2 i j).1.aestronglyMeasurable.mul (hdiff_H1.2 i j).1.aestronglyMeasurable
        have hinv_cont : Continuous (fun y : ℝ => (Real.sqrt (y ^ 2 + ε ^ 2))⁻¹) :=
          (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).inv₀ fun y =>
            (Real.sqrt_pos.mpr (show 0 < y ^ 2 + ε ^ 2 by positivity)).ne'
        have hden_inv : AEStronglyMeasurable
            (fun x => (Real.sqrt ((frobeniusNorm (Dε n x)) ^ 2 + ε ^ 2))⁻¹) (volume.restrict Ω) :=
          hinv_cont.comp_aestronglyMeasurable (hint_frob_gen (Dε n) fun i j => ((huε_H1 n).2 i j).1).aestronglyMeasurable
        have hmeas_t2 : AEStronglyMeasurable
            (fun x => g * ((∑ i : Fin d, ∑ j : Fin d, Dε n x i j * (Dε n x i j - D x i j)) /
              Real.sqrt ((frobeniusNorm (Dε n x)) ^ 2 + ε ^ 2))) (volume.restrict Ω) := by
          have heq : (fun x => g * ((∑ i : Fin d, ∑ j : Fin d, Dε n x i j * (Dε n x i j - D x i j)) /
              Real.sqrt ((frobeniusNorm (Dε n x)) ^ 2 + ε ^ 2))) =
              fun x => g * ((∑ i : Fin d, ∑ j : Fin d, Dε n x i j * (Dε n x i j - D x i j)) *
                (Real.sqrt ((frobeniusNorm (Dε n x)) ^ 2 + ε ^ 2))⁻¹) := by
            ext x; rw [div_eq_mul_inv]
          rw [heq]
          exact (hnum_m.mul hden_inv).const_mul g
        refine ((hint_frob_gen (fun x i j => Dε n x i j - D x i j) fun i j => (hdiff_H1.2 i j).1).const_mul g).mono'
          hmeas_t2 (Filter.Eventually.of_forall fun x => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hg, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
        refine mul_le_mul_of_nonneg_left ?_ hg
        have hpos : 0 < Real.sqrt ((frobeniusNorm (Dε n x)) ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr (by positivity)
        rw [div_le_iff₀ hpos]
        have hcs := frob_inner_le_mul (Dε n x) (fun i j => Dε n x i j - D x i j)
        have hle : frobeniusNorm (Dε n x) ≤ Real.sqrt ((frobeniusNorm (Dε n x)) ^ 2 + ε ^ 2) := by
          nlinarith [frobeniusNorm_nonneg (Dε n x), Real.sqrt_nonneg ((frobeniusNorm (Dε n x)) ^ 2 + ε ^ 2),
            Real.sq_sqrt (show 0 ≤ (frobeniusNorm (Dε n x)) ^ 2 + ε ^ 2 by positivity)]
        rw [mul_comm]
        exact hcs.trans (mul_le_mul_of_nonneg_right hle (frobeniusNorm_nonneg _))
      have hmono : (∫ x in Ω, g * (frobeniusNorm (Dε n x) - frobeniusNorm (D x))) -
          (∫ x in Ω, g * ((∑ i : Fin d, ∑ j : Fin d, Dε n x i j * (Dε n x i j - D x i j)) /
            Real.sqrt ((frobeniusNorm (Dε n x)) ^ 2 + ε ^ 2))) ≤
          g * (volume Ω).toReal * ε := by
        rw [← integral_sub hint_term1 hint_term2]
        have hconst : ∫ _x in Ω, (g * ε) = g * (volume Ω).toReal * ε := by
          simp only [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ]; ring
        rw [← hconst]
        refine integral_mono (hint_term1.sub hint_term2) (integrable_const _) fun x => ?_
        have hpt := frob_monotone_eps hε (Dε n x) (D x)
        have hmul := mul_le_mul_of_nonneg_left hpt hg
        linarith
      exact hcomb.trans hmono
  have ht_upper : Tendsto (fun n : ℕ => g * (volume Ω).toReal * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := g * (volume Ω).toReal)).mul
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_upper
    (fun n => (hbound n).1) (fun n => (hbound n).2)

end
end OMA.P_arxiv_2404_18333_R1_H3

theorem OMA.solution : OMA.R_arxiv_2404_18333_R1.H3 := by
  intro d _hd Ω hΩ g hg f u D hf hsol
  obtain ⟨C_P, hCP, hPoincare⟩ := OMA.P_arxiv_2404_18333_R1_H3_Poincare.poincare_on_c31 hΩ
  exact OMA.P_arxiv_2404_18333_R1_H3.h3_of_poincare hΩ.2.2.1 g hg f u D hf hsol C_P hCP hPoincare

import OMAStatements.S_mo_120278
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

namespace OMA.P_mo_120278

open MeasureTheory Set Filter Topology Real
open OMA.S_mo_120278
open scoped ContDiff SchwartzMap InnerProductSpace FourierTransform ENNReal BigOperators Pointwise

noncomputable section

/-!
## Section 1: Elementary helpers and radial integral bounds on `Space n`
-/

private lemma natCast_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞) :=
  WithTop.coe_le_coe.mpr le_top

private def basisVec {n : ℕ} (j : Fin n) : Space n :=
  EuclideanSpace.single j (1 : ℝ)

private lemma norm_basisVec {n : ℕ} (j : Fin n) : ‖basisVec j‖ = 1 := by
  simp [basisVec]

private lemma inner_basisVec_left {n : ℕ} (j : Fin n) (x : Space n) :
    ⟪basisVec j, x⟫_ℝ = x j := by
  simp [basisVec, EuclideanSpace.inner_single_left]

private lemma inner_basisVec_right {n : ℕ} (j : Fin n) (x : Space n) :
    ⟪x, basisVec j⟫_ℝ = x j := by
  rw [real_inner_comm, inner_basisVec_left]

private lemma sum_sq_eq_norm_sq {n : ℕ} (x : Space n) :
    (∑ j : Fin n, (x j) ^ 2) = ‖x‖ ^ 2 := by
  simpa using (EuclideanSpace.real_norm_sq_eq x).symm

private lemma finrank_space (n : ℕ) : Module.finrank ℝ (Space n) = n :=
  finrank_euclideanSpace_fin

private lemma measure_singleton_zero {n : ℕ} (hn : 0 < n) :
    (volume : Measure (Space n)) ({0} : Set (Space n)) = 0 := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  haveI : Nontrivial (Space n) := by
    refine ⟨0, basisVec ⟨0, hn⟩, ?_⟩
    intro h
    have h1 := norm_basisVec (⟨0, hn⟩ : Fin n)
    rw [← h, norm_zero] at h1
    norm_num at h1
  exact measure_singleton (0 : Space n)

private lemma integrable_one_add_norm_pow {n r : ℕ} (hr : n < r) :
    Integrable (fun ξ : Space n => ((1 + ‖ξ‖) ^ r)⁻¹) (volume : Measure (Space n)) := by
  have hnr : (Module.finrank ℝ (Space n) : ℝ) < (r : ℝ) := by
    rw [finrank_space]
    exact_mod_cast hr
  have hint := integrable_one_add_norm (E := Space n) (μ := volume) hnr
  refine hint.congr (Eventually.of_forall fun ξ => ?_)
  dsimp only
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast]

private lemma tsum_ennreal_geom_lt_top {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    tsum (fun j : ℕ => ENNReal.ofReal (r ^ j)) < (∞ : ℝ≥0∞) := by
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hle : tsum (fun j : ℕ => ENNReal.ofReal (r ^ j)) ≤ ENNReal.ofReal ((1 - r)⁻¹) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => pow_nonneg hr0 j)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [geom_sum_eq hr1.ne, div_eq_mul_inv]
    have hpow : 0 ≤ r ^ N := pow_nonneg hr0 N
    have hle1 : 1 - r ^ N ≤ 1 := by linarith
    have hle2 : r ^ N - 1 ≥ -1 := by linarith
    calc (r ^ N - 1) * (r - 1)⁻¹
        = (1 - r ^ N) * (1 - r)⁻¹ := by
          have hne : r - 1 ≠ 0 := sub_ne_zero.mpr hr1.ne
          have hne' : 1 - r ≠ 0 := h1r.ne'
          field_simp
          ring
      _ ≤ 1 * (1 - r)⁻¹ := mul_le_mul_of_nonneg_right hle1 (inv_nonneg.mpr h1r.le)
      _ = (1 - r)⁻¹ := one_mul _
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

/-- Dyadic shell proof of local integrability of `‖x‖ ^ (-s)` on the closed unit ball
for `0 < s < n`. -/
private lemma integrableOn_norm_rpow_neg_closedBall {n : ℕ} (hn : 0 < n) {s : ℝ}
    (hs0 : 0 < s) (hsn : s < (n : ℝ)) :
    IntegrableOn (fun x : Space n => ‖x‖ ^ (-s)) (Metric.closedBall 0 1) volume := by
  have hmeas : AEStronglyMeasurable (fun x : Space n => ‖x‖ ^ (-s))
      (volume.restrict (Metric.closedBall 0 1)) := by
    have hm : Measurable (fun x : Space n => ‖x‖ ^ (-s)) :=
      (continuous_norm.measurable).pow_const (-s)
    exact hm.aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have h0 : (volume : Measure (Space n)) ({0} : Set (Space n)) = 0 := measure_singleton_zero hn
  have hcov : Metric.closedBall (0 : Space n) 1 \ {0} ⊆
      ⋃ j : ℕ, Metric.closedBall (0 : Space n) ((2 : ℝ)⁻¹ ^ j) \
        Metric.closedBall (0 : Space n) ((2 : ℝ)⁻¹ ^ (j + 1)) := by
    intro x hx
    rw [mem_diff, mem_closedBall_zero_iff, mem_singleton_iff] at hx
    have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx.2
    have hlog : 0 ≤ Real.log (‖x‖⁻¹) / Real.log 2 := by
      apply div_nonneg
      · exact Real.log_nonneg (one_le_inv₀ hxp |>.mpr hx.1)
      · exact (Real.log_pos one_lt_two).le
    let j : ℕ := Nat.floor (Real.log (‖x‖⁻¹) / Real.log 2)
    refine mem_iUnion.mpr ⟨j, ?_⟩
    rw [mem_diff, mem_closedBall_zero_iff, mem_closedBall_zero_iff, not_le]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hj_le : (j : ℝ) ≤ Real.log (‖x‖⁻¹) / Real.log 2 := Nat.floor_le hlog
    have hj_lt : Real.log (‖x‖⁻¹) / Real.log 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
    constructor
    · have h1 : (j : ℝ) * Real.log 2 ≤ Real.log (‖x‖⁻¹) := (le_div_iff₀ hlog2).mp hj_le
      have h2 : (2 : ℝ) ^ j ≤ ‖x‖⁻¹ := by
        have hexp := Real.exp_le_exp.mpr h1
        rw [Real.exp_log (inv_pos.mpr hxp)] at hexp
        have hpow : Real.exp ((j : ℝ) * Real.log 2) = (2 : ℝ) ^ j := by
          rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
        rwa [hpow] at hexp
      rw [inv_pow]
      exact (le_inv_comm₀ (by positivity) hxp).mp h2
    · have h1 : Real.log (‖x‖⁻¹) < ((j : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hj_lt
      have h2 : ‖x‖⁻¹ < (2 : ℝ) ^ (j + 1) := by
        have hexp := Real.exp_lt_exp.mpr h1
        rw [Real.exp_log (inv_pos.mpr hxp)] at hexp
        have hpow : Real.exp (((j : ℝ) + 1) * Real.log 2) = (2 : ℝ) ^ (j + 1) := by
          have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
          rw [← hcast, Real.exp_nat_mul, Real.exp_log zero_lt_two]
        rwa [hpow] at hexp
      rw [inv_pow]
      exact (inv_lt_comm₀ hxp (by positivity)).mp h2
  have hdiff_eq : ∫⁻ x in Metric.closedBall (0 : Space n) 1, ‖‖x‖ ^ (-s)‖ₑ ∂volume =
      ∫⁻ x in Metric.closedBall (0 : Space n) 1 \ {0}, ‖‖x‖ ^ (-s)‖ₑ ∂volume := by
    refine setLIntegral_congr ?_
    have h0' : ∀ᵐ x : Space n ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simpa using h0
    filter_upwards [h0'] with x hx
    exact propext ⟨fun h => ⟨h, hx⟩, fun h => h.1⟩
  rw [hdiff_eq]
  refine lt_of_le_of_lt (lintegral_mono_set hcov) ?_
  refine lt_of_le_of_lt (lintegral_iUnion_le _ _) ?_
  let r : ℝ := (2 : ℝ) ^ (s - (n : ℝ))
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    have hneg : s - (n : ℝ) < 0 := sub_neg.mpr hsn
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hneg
  have hterm : ∀ j : ℕ,
      (∫⁻ x in Metric.closedBall (0 : Space n) ((2 : ℝ)⁻¹ ^ j) \
          Metric.closedBall (0 : Space n) ((2 : ℝ)⁻¹ ^ (j + 1)),
          ‖‖x‖ ^ (-s)‖ₑ ∂volume) ≤
        (ENNReal.ofReal ((2 : ℝ) ^ s) * volume (Metric.ball (0 : Space n) 1)) *
          ENNReal.ofReal (r ^ j) := by
    intro j
    have hbd : ∀ x ∈ Metric.closedBall (0 : Space n) ((2 : ℝ)⁻¹ ^ j) \
        Metric.closedBall (0 : Space n) ((2 : ℝ)⁻¹ ^ (j + 1)),
        ‖‖x‖ ^ (-s)‖ₑ ≤ ENNReal.ofReal ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * s)) := by
      intro x hx
      rw [mem_diff, mem_closedBall_zero_iff, mem_closedBall_zero_iff, not_le] at hx
      have hxp : 0 < ‖x‖ := lt_trans (by positivity) hx.2
      have hnonneg : 0 ≤ ‖x‖ ^ (-s) := Real.rpow_nonneg hxp.le (-s)
      rw [Real.enorm_eq_ofReal hnonneg]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ‖x‖ ^ (-s) ≤ ((2 : ℝ)⁻¹ ^ (j + 1)) ^ (-s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hx.2.le (neg_nonpos.mpr hs0.le)
      refine h1.trans_eq ?_
      rw [inv_pow, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv,
        ← Real.rpow_natCast (2 : ℝ) (j + 1), ← Real.rpow_mul zero_le_two]
    calc ∫⁻ x in Metric.closedBall (0 : Space n) ((2 : ℝ)⁻¹ ^ j) \
            Metric.closedBall (0 : Space n) ((2 : ℝ)⁻¹ ^ (j + 1)), ‖‖x‖ ^ (-s)‖ₑ ∂volume
        ≤ ∫⁻ _ in Metric.closedBall (0 : Space n) ((2 : ℝ)⁻¹ ^ j) \
            Metric.closedBall (0 : Space n) ((2 : ℝ)⁻¹ ^ (j + 1)),
            ENNReal.ofReal ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * s)) ∂volume := by
          refine setLIntegral_mono_ae ?_ (Eventually.of_forall fun x hx => hbd x hx)
          exact measurable_const.aemeasurable
      _ = ENNReal.ofReal ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * s)) *
            volume (Metric.closedBall (0 : Space n) ((2 : ℝ)⁻¹ ^ j) \
              Metric.closedBall (0 : Space n) ((2 : ℝ)⁻¹ ^ (j + 1))) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * s)) *
            volume (Metric.closedBall (0 : Space n) ((2 : ℝ)⁻¹ ^ j)) := by
          gcongr
          exact diff_subset
      _ = ENNReal.ofReal ((2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * s)) *
            (ENNReal.ofReal (((2 : ℝ)⁻¹ ^ j) ^ n) * volume (Metric.ball (0 : Space n) 1)) := by
          rw [Measure.addHaar_closedBall volume (0 : Space n) (by positivity), finrank_space]
      _ = (ENNReal.ofReal ((2 : ℝ) ^ s) * volume (Metric.ball (0 : Space n) 1)) *
            ENNReal.ofReal (r ^ j) := by
          have hreal : (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) * s) * ((2 : ℝ)⁻¹ ^ j) ^ n =
              (2 : ℝ) ^ s * r ^ j := by
            have hinv : ((2 : ℝ)⁻¹ ^ j) ^ n = (2 : ℝ) ^ (-((j : ℝ) * (n : ℝ))) := by
              rw [inv_pow, inv_pow, ← pow_mul, ← Real.rpow_natCast (2 : ℝ) (j * n),
                ← Real.rpow_neg zero_le_two]
              push_cast
              rfl
            have hrj : r ^ j = (2 : ℝ) ^ ((j : ℝ) * (s - (n : ℝ))) := by
              dsimp only [r]
              rw [← Real.rpow_natCast ((2 : ℝ) ^ (s - (n : ℝ))) j,
                ← Real.rpow_mul zero_le_two, mul_comm]
            rw [hinv, hrj, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
            congr 1
            push_cast
            ring
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hreal,
            ENNReal.ofReal_mul (by positivity)]
          ring
  refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_lt_top ?_ (tsum_ennreal_geom_lt_top hr0 hr1)
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

/-- Tail bound by scaling `ξ = R • η`: for `n < α` and `1 ≤ R`,
`∫ ξ in (ball 0 R)ᶜ, ((1 + ‖ξ‖) ^ α)⁻¹ ≤ C * R ^ (n - α)`. -/
private lemma integral_tail_one_add_norm_le {n α : ℕ} (hα : n < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      ∫ ξ in (Metric.ball (0 : Space n) R)ᶜ, ((1 + ‖ξ‖) ^ α)⁻¹ ∂volume ≤
        C * R ^ ((n : ℝ) - (α : ℝ)) := by
  have hint : Integrable (fun η : Space n => ((1 + ‖η‖) ^ α)⁻¹) volume :=
    integrable_one_add_norm_pow hα
  let C : ℝ := (2 : ℝ) ^ α * (∫ η : Space n, ((1 + ‖η‖) ^ α)⁻¹ ∂volume) + 1
  have hC : 0 < C := by
    have hnn : 0 ≤ ∫ η : Space n, ((1 + ‖η‖) ^ α)⁻¹ ∂volume :=
      integral_nonneg fun _ => by positivity
    positivity
  refine ⟨C, hC, fun R hR => ?_⟩
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hset : R • (Metric.ball (0 : Space n) 1)ᶜ = (Metric.ball (0 : Space n) R)ᶜ := by
    ext ξ
    constructor
    · rintro ⟨η, hη, rfl⟩
      simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hη ⊢
      rw [norm_smul, Real.norm_of_nonneg hRpos.le]
      nlinarith
    · intro hξ
      refine ⟨R⁻¹ • ξ, ?_, smul_inv_smul₀ hRpos.ne' ξ⟩
      simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hξ ⊢
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
      exact (le_inv_mul_iff₀ hRpos).mpr (by linarith)
  have hscale := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Space n)))
    (fun ξ : Space n => (‖ξ‖ ^ α)⁻¹) (Metric.ball (0 : Space n) 1)ᶜ hRpos
  rw [finrank_space, hset] at hscale
  have h_inv_int : IntegrableOn (fun η : Space n => (‖η‖ ^ α)⁻¹)
      (Metric.ball (0 : Space n) 1)ᶜ volume := by
    refine (hint.const_mul ((2 : ℝ) ^ α)).integrableOn.mono' ?_ ?_
    · exact ((continuous_norm.measurable.pow_const α).inv).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_ball.compl] with η hη
      simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hη
      have hηp : 0 < ‖η‖ := lt_of_lt_of_le zero_lt_one hη
      rw [Real.norm_of_nonneg (by positivity)]
      have h12 : 1 + ‖η‖ ≤ 2 * ‖η‖ := by linarith
      calc (‖η‖ ^ α)⁻¹ = (2 : ℝ) ^ α * ((2 * ‖η‖) ^ α)⁻¹ := by
            rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        _ ≤ (2 : ℝ) ^ α * ((1 + ‖η‖) ^ α)⁻¹ := by
            gcongr
  have h_le_norm : ∫ ξ in (Metric.ball (0 : Space n) R)ᶜ, ((1 + ‖ξ‖) ^ α)⁻¹ ∂volume ≤
      ∫ ξ in (Metric.ball (0 : Space n) R)ᶜ, (‖ξ‖ ^ α)⁻¹ ∂volume := by
    have h_int_R : IntegrableOn (fun ξ : Space n => (‖ξ‖ ^ α)⁻¹)
        (Metric.ball (0 : Space n) R)ᶜ volume := by
      have hsub : (Metric.ball (0 : Space n) R)ᶜ ⊆ (Metric.ball (0 : Space n) 1)ᶜ :=
        compl_subset_compl.mpr (Metric.ball_subset_ball hR)
      exact h_inv_int.mono_set hsub
    refine setIntegral_mono_on hint.integrableOn h_int_R measurableSet_ball.compl fun ξ hξ => ?_
    simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hξ
    have hξp : 0 < ‖ξ‖ := lt_of_lt_of_le hRpos hξ
    gcongr
    linarith
  have h_eq_R : ∫ ξ in (Metric.ball (0 : Space n) R)ᶜ, (‖ξ‖ ^ α)⁻¹ ∂volume =
      R ^ ((n : ℝ) - (α : ℝ)) * ∫ η in (Metric.ball (0 : Space n) 1)ᶜ, (‖η‖ ^ α)⁻¹ ∂volume := by
    have hsimp : (∫ η in (Metric.ball (0 : Space n) 1)ᶜ, (‖R • η‖ ^ α)⁻¹ ∂volume) =
        (R ^ α)⁻¹ * ∫ η in (Metric.ball (0 : Space n) 1)ᶜ, (‖η‖ ^ α)⁻¹ ∂volume := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_ball.compl fun η _ => ?_
      rw [norm_smul, Real.norm_of_nonneg hRpos.le, mul_pow, mul_inv]
    rw [hsimp, smul_eq_mul] at hscale
    have hmul := congrArg (fun t => R ^ n * t) hscale
    rw [← mul_assoc (R ^ n) ((R ^ n)⁻¹), mul_inv_cancel₀ (pow_ne_zero n hRpos.ne'), one_mul] at hmul
    rw [← hmul, ← mul_assoc]
    congr 1
    rw [Real.rpow_sub hRpos, Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv]
  have h_unit : ∫ η in (Metric.ball (0 : Space n) 1)ᶜ, (‖η‖ ^ α)⁻¹ ∂volume ≤
      (2 : ℝ) ^ α * ∫ η : Space n, ((1 + ‖η‖) ^ α)⁻¹ ∂volume := by
    calc ∫ η in (Metric.ball (0 : Space n) 1)ᶜ, (‖η‖ ^ α)⁻¹ ∂volume
        ≤ ∫ η in (Metric.ball (0 : Space n) 1)ᶜ, (2 : ℝ) ^ α * ((1 + ‖η‖) ^ α)⁻¹ ∂volume := by
          refine setIntegral_mono_on h_inv_int (hint.const_mul _).integrableOn
            measurableSet_ball.compl fun η hη => ?_
          simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt] at hη
          have hηp : 0 < ‖η‖ := lt_of_lt_of_le zero_lt_one hη
          have h12 : 1 + ‖η‖ ≤ 2 * ‖η‖ := by linarith
          calc (‖η‖ ^ α)⁻¹ = (2 : ℝ) ^ α * ((2 * ‖η‖) ^ α)⁻¹ := by
                rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
            _ ≤ (2 : ℝ) ^ α * ((1 + ‖η‖) ^ α)⁻¹ := by gcongr
      _ = (2 : ℝ) ^ α * ∫ η in (Metric.ball (0 : Space n) 1)ᶜ, ((1 + ‖η‖) ^ α)⁻¹ ∂volume :=
          integral_const_mul _ _
      _ ≤ (2 : ℝ) ^ α * ∫ η : Space n, ((1 + ‖η‖) ^ α)⁻¹ ∂volume :=
          mul_le_mul_of_nonneg_left
            (setIntegral_le_integral hint (Eventually.of_forall fun _ => by positivity))
            (by positivity)
  calc ∫ ξ in (Metric.ball (0 : Space n) R)ᶜ, ((1 + ‖ξ‖) ^ α)⁻¹ ∂volume
      ≤ R ^ ((n : ℝ) - (α : ℝ)) *
          ∫ η in (Metric.ball (0 : Space n) 1)ᶜ, (‖η‖ ^ α)⁻¹ ∂volume := h_le_norm.trans_eq h_eq_R
    _ ≤ R ^ ((n : ℝ) - (α : ℝ)) *
          ((2 : ℝ) ^ α * ∫ η : Space n, ((1 + ‖η‖) ^ α)⁻¹ ∂volume) := by
        gcongr
    _ ≤ R ^ ((n : ℝ) - (α : ℝ)) * C := by
        gcongr
        dsimp only [C]; linarith
    _ = C * R ^ ((n : ℝ) - (α : ℝ)) := mul_comm _ _

/-- Ball bound in all three regimes (`m < n + k`, `m = n + k`, `m > n + k`) for `1 ≤ R`. -/
private lemma integral_ball_one_add_norm_le {n : ℕ} (hn : 0 < n) (m k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R →
      ∫ ξ in Metric.closedBall (0 : Space n) (2 * R),
        (1 + ‖ξ‖) ^ ((k : ℝ) - (m : ℝ)) ∂volume ≤ C * localBound m (n + k) R⁻¹ := by
  let v1 : ℝ := (volume : Measure (Space n)).real (Metric.ball 0 1)
  have hv1_nn : 0 ≤ v1 := ENNReal.toReal_nonneg
  by_cases hlt : m < n + k
  · -- Regime 1: m < n + k, localBound m (n + k) R⁻¹ = R ^ (n + k - m)
    by_cases hmk : m ≤ k
    · -- Subregime 1a: m ≤ k, exponent k - m ≥ 0
      let C : ℝ := (3 : ℝ) ^ (k - m) * (2 : ℝ) ^ n * v1 + 1
      refine ⟨C, by positivity, fun R hR => ?_⟩
      have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
      have hsub : (k : ℝ) - (m : ℝ) = ((k - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub hmk]
      have hcont : Continuous (fun ξ : Space n => (1 + ‖ξ‖) ^ ((k : ℝ) - (m : ℝ))) := by
        rw [hsub]
        simp_rw [Real.rpow_natCast]
        fun_prop
      have hint_ball : IntegrableOn (fun ξ : Space n => (1 + ‖ξ‖) ^ ((k : ℝ) - (m : ℝ)))
          (Metric.closedBall 0 (2 * R)) volume :=
        hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (2 * R))
      have hpt : ∀ ξ ∈ Metric.closedBall (0 : Space n) (2 * R),
          (1 + ‖ξ‖) ^ ((k : ℝ) - (m : ℝ)) ≤ (3 * R) ^ (k - m) := by
        intro ξ hξ
        rw [mem_closedBall_zero_iff] at hξ
        rw [hsub, Real.rpow_natCast]
        gcongr
        linarith
      have h1 : ∫ ξ in Metric.closedBall (0 : Space n) (2 * R),
          (1 + ‖ξ‖) ^ ((k : ℝ) - (m : ℝ)) ∂volume ≤
          ((3 * R) ^ (k - m)) * ((2 * R) ^ n * v1) := by
        calc ∫ ξ in Metric.closedBall (0 : Space n) (2 * R),
              (1 + ‖ξ‖) ^ ((k : ℝ) - (m : ℝ)) ∂volume
            ≤ ∫ _ in Metric.closedBall (0 : Space n) (2 * R), (3 * R) ^ (k - m) ∂volume := by
              refine setIntegral_mono_on hint_ball
                (integrableOn_const (hs := measure_closedBall_lt_top.ne))
                measurableSet_closedBall hpt
          _ = (volume : Measure (Space n)).real (Metric.closedBall 0 (2 * R)) *
                (3 * R) ^ (k - m) := by
              rw [setIntegral_const, smul_eq_mul]
          _ = (3 * R) ^ (k - m) * ((2 * R) ^ n * v1) := by
              rw [Measure.addHaar_real_closedBall volume (0 : Space n) (by positivity),
                finrank_space]
              ring
      have hloc : localBound m (n + k) R⁻¹ = R ^ ((n + k - m : ℕ) : ℝ) := by
        simp only [localBound, if_pos hlt, Real.inv_rpow hRpos.le, ← Real.rpow_neg hRpos.le]
        congr 1
        rw [Nat.cast_sub (le_of_lt hlt)]
        push_cast
        ring
      rw [hloc, Real.rpow_natCast]
      refine h1.trans ?_
      have hpow : (3 * R) ^ (k - m) * ((2 * R) ^ n * v1) =
          ((3 : ℝ) ^ (k - m) * (2 : ℝ) ^ n * v1) * R ^ (n + k - m) := by
        rw [mul_pow, mul_pow]
        have hexp : (k - m) + n = n + k - m := by omega
        calc (3 : ℝ) ^ (k - m) * R ^ (k - m) * ((2 : ℝ) ^ n * R ^ n * v1)
            = ((3 : ℝ) ^ (k - m) * (2 : ℝ) ^ n * v1) * (R ^ (k - m) * R ^ n) := by ring
          _ = ((3 : ℝ) ^ (k - m) * (2 : ℝ) ^ n * v1) * R ^ ((k - m) + n) := by rw [← pow_add]
          _ = ((3 : ℝ) ^ (k - m) * (2 : ℝ) ^ n * v1) * R ^ (n + k - m) := by rw [hexp]
      rw [hpow]
      gcongr
      dsimp only [C]; linarith
    · -- Subregime 1b: k < m < n + k, exponent -s with 0 < s = m - k < n
      push_neg at hmk
      let s : ℝ := (m : ℝ) - (k : ℝ)
      have hs0 : 0 < s := by dsimp only [s]; exact sub_pos.mpr (by exact_mod_cast hmk)
      have hsn : s < (n : ℝ) := by
        dsimp only [s]
        have hlt' : (m : ℝ) < (n : ℝ) + (k : ℝ) := by exact_mod_cast hlt
        linarith
      have hint_unit : IntegrableOn (fun η : Space n => ‖η‖ ^ (-s))
          (Metric.closedBall 0 1) volume :=
        integrableOn_norm_rpow_neg_closedBall hn hs0 hsn
      let C : ℝ := (2 : ℝ) ^ ((n : ℝ) - s) *
        (∫ η in Metric.closedBall (0 : Space n) 1, ‖η‖ ^ (-s) ∂volume) + 1
      have hC : 0 < C := by
        have hnn : 0 ≤ ∫ η in Metric.closedBall (0 : Space n) 1, ‖η‖ ^ (-s) ∂volume :=
          setIntegral_nonneg measurableSet_closedBall fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
        positivity
      refine ⟨C, hC, fun R hR => ?_⟩
      have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
      have h2Rpos : 0 < 2 * R := by positivity
      have hset : (2 * R) • Metric.closedBall (0 : Space n) 1 =
          Metric.closedBall (0 : Space n) (2 * R) := by
        ext ξ
        constructor
        · rintro ⟨η, hη, rfl⟩
          rw [mem_closedBall_zero_iff] at hη ⊢
          rw [norm_smul, Real.norm_of_nonneg h2Rpos.le]
          nlinarith
        · intro hξ
          refine ⟨(2 * R)⁻¹ • ξ, ?_, smul_inv_smul₀ h2Rpos.ne' ξ⟩
          rw [mem_closedBall_zero_iff] at hξ ⊢
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h2Rpos.le)]
          exact (inv_mul_le_iff₀ h2Rpos).mpr (by linarith)
      have hscale := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Space n)))
        (fun ξ : Space n => ‖ξ‖ ^ (-s)) (Metric.closedBall (0 : Space n) 1) h2Rpos
      rw [finrank_space, hset] at hscale
      have h_eq_2R : ∫ ξ in Metric.closedBall (0 : Space n) (2 * R), ‖ξ‖ ^ (-s) ∂volume =
          (2 * R) ^ ((n : ℝ) - s) *
            ∫ η in Metric.closedBall (0 : Space n) 1, ‖η‖ ^ (-s) ∂volume := by
        have hsimp : ∫ η in Metric.closedBall (0 : Space n) 1, ‖(2 * R) • η‖ ^ (-s) ∂volume =
            (2 * R) ^ (-s) *
              ∫ η in Metric.closedBall (0 : Space n) 1, ‖η‖ ^ (-s) ∂volume := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_closedBall fun η _ => ?_
          rw [norm_smul, Real.norm_of_nonneg h2Rpos.le,
            Real.mul_rpow h2Rpos.le (norm_nonneg η)]
        rw [hsimp, smul_eq_mul] at hscale
        have hmul := congrArg (fun t => (2 * R) ^ n * t) hscale
        rw [← mul_assoc ((2 * R) ^ n) (((2 * R) ^ n)⁻¹), mul_inv_cancel₀ (pow_ne_zero n h2Rpos.ne'), one_mul] at hmul
        rw [← hmul, ← mul_assoc]
        congr 1
        rw [← Real.rpow_natCast (2 * R) n, ← Real.rpow_add h2Rpos, sub_eq_add_neg]
      have h_int_2R : IntegrableOn (fun ξ : Space n => ‖ξ‖ ^ (-s))
          (Metric.closedBall (0 : Space n) (2 * R)) volume := by
        have hcomp : IntegrableOn (fun η : Space n => ‖(2 * R) • η‖ ^ (-s))
            (Metric.closedBall 0 1) volume := by
          refine IntegrableOn.congr_fun (hint_unit.const_mul ((2 * R) ^ (-s))) (fun η _ => ?_)
            measurableSet_closedBall
          rw [norm_smul, Real.norm_of_nonneg h2Rpos.le,
            Real.mul_rpow h2Rpos.le (norm_nonneg η)]
        have hcomp_ind : Integrable
            (Set.indicator (Metric.closedBall (0 : Space n) 1)
              (fun η : Space n => ‖(2 * R) • η‖ ^ (-s))) volume :=
          hcomp.integrable_indicator measurableSet_closedBall
        have hscaled : Integrable
            (fun ξ : Space n => Set.indicator (Metric.closedBall (0 : Space n) 1)
              (fun η : Space n => ‖(2 * R) • η‖ ^ (-s)) ((2 * R)⁻¹ • ξ)) volume :=
          hcomp_ind.comp_smul (inv_ne_zero h2Rpos.ne')
        have heq_ind : (fun ξ : Space n => Set.indicator (Metric.closedBall (0 : Space n) 1)
            (fun η : Space n => ‖(2 * R) • η‖ ^ (-s)) ((2 * R)⁻¹ • ξ)) =
            Set.indicator (Metric.closedBall (0 : Space n) (2 * R)) (fun ξ => ‖ξ‖ ^ (-s)) := by
          ext ξ
          have hmem : (2 * R)⁻¹ • ξ ∈ Metric.closedBall (0 : Space n) 1 ↔
              ξ ∈ Metric.closedBall (0 : Space n) (2 * R) := by
            rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_smul,
              Real.norm_of_nonneg (inv_nonneg.mpr h2Rpos.le), inv_mul_le_iff₀ h2Rpos, mul_one]
          by_cases hξ : ξ ∈ Metric.closedBall (0 : Space n) (2 * R)
          · rw [Set.indicator_of_mem (hmem.mpr hξ), Set.indicator_of_mem hξ,
              smul_inv_smul₀ h2Rpos.ne']
          · rw [Set.indicator_of_notMem (mt hmem.mp hξ), Set.indicator_of_notMem hξ]
        rw [heq_ind, integrable_indicator_iff measurableSet_closedBall] at hscaled
        exact hscaled
      have hcont_lhs : Continuous (fun ξ : Space n => (1 + ‖ξ‖) ^ ((k : ℝ) - (m : ℝ))) := by
        have hpos : ∀ ξ : Space n, 0 < 1 + ‖ξ‖ := fun ξ => by positivity
        exact Continuous.rpow_const (continuous_const.add continuous_norm) fun ξ =>
          Or.inl (hpos ξ).ne'
      have hint_lhs : IntegrableOn (fun ξ : Space n => (1 + ‖ξ‖) ^ ((k : ℝ) - (m : ℝ)))
          (Metric.closedBall (0 : Space n) (2 * R)) volume :=
        hcont_lhs.continuousOn.integrableOn_compact (isCompact_closedBall 0 (2 * R))
      have hle_ae : ∫ ξ in Metric.closedBall (0 : Space n) (2 * R),
          (1 + ‖ξ‖) ^ ((k : ℝ) - (m : ℝ)) ∂volume ≤
          ∫ ξ in Metric.closedBall (0 : Space n) (2 * R), ‖ξ‖ ^ (-s) ∂volume := by
        refine setIntegral_mono_ae_restrict hint_lhs h_int_2R ?_
        have h0ae : ∀ᵐ ξ ∂(volume.restrict (Metric.closedBall (0 : Space n) (2 * R))),
            ξ ≠ 0 := by
          rw [ae_restrict_iff' measurableSet_closedBall]
          have : ({0} : Set (Space n))ᶜ ∈ ae (volume : Measure (Space n)) := by
            rw [mem_ae_iff, compl_compl]
            exact measure_singleton_zero hn
          filter_upwards [this] with ξ hξ _
          exact hξ
        filter_upwards [h0ae] with ξ hξ
        have hξp : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
        have heq_exp : (k : ℝ) - (m : ℝ) = -s := by dsimp only [s]; ring
        rw [heq_exp]
        exact Real.rpow_le_rpow_of_nonpos hξp (by linarith) (neg_nonpos.mpr hs0.le)
      have hloc : localBound m (n + k) R⁻¹ = R ^ ((n : ℝ) - s) := by
        simp only [localBound, if_pos hlt, Real.inv_rpow hRpos.le, ← Real.rpow_neg hRpos.le]
        congr 1
        dsimp only [s]
        push_cast
        ring
      rw [hloc]
      calc ∫ ξ in Metric.closedBall (0 : Space n) (2 * R),
            (1 + ‖ξ‖) ^ ((k : ℝ) - (m : ℝ)) ∂volume
          ≤ (2 * R) ^ ((n : ℝ) - s) *
              ∫ η in Metric.closedBall (0 : Space n) 1, ‖η‖ ^ (-s) ∂volume :=
            hle_ae.trans_eq h_eq_2R
        _ = ((2 : ℝ) ^ ((n : ℝ) - s) *
              ∫ η in Metric.closedBall (0 : Space n) 1, ‖η‖ ^ (-s) ∂volume) *
              R ^ ((n : ℝ) - s) := by
            rw [Real.mul_rpow zero_le_two hRpos.le]; ring
        _ ≤ C * R ^ ((n : ℝ) - s) := by
            gcongr
            dsimp only [C]; linarith
  · by_cases heq : m = n + k
    · -- Regime 2: m = n + k, exponent = -n, dyadic shells give C * (1 + |log R⁻¹|)
      let C : ℝ := (2 : ℝ) ^ n * v1 * (3 + 1 / Real.log 2) + 1
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      refine ⟨C, by positivity, fun R hR => ?_⟩
      have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
      have hloc : localBound m (n + k) R⁻¹ = 1 + Real.log R := by
        simp only [localBound, if_neg hlt, if_pos heq, Real.log_inv, abs_neg,
          abs_of_nonneg (Real.log_nonneg hR)]
      rw [hloc]
      let N : ℕ := Nat.floor (Real.log (2 * R) / Real.log 2)
      have hN_bound : (2 : ℝ) * R ≤ (2 : ℝ) ^ (N + 1) := by
        have hlt_floor : Real.log (2 * R) / Real.log 2 < (N : ℝ) + 1 := Nat.lt_floor_add_one _
        have h1 : Real.log (2 * R) < ((N : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hlt_floor
        have hexp := (Real.exp_lt_exp.mpr h1).le
        rw [Real.exp_log (by positivity)] at hexp
        have hpow : Real.exp (((N : ℝ) + 1) * Real.log 2) = (2 : ℝ) ^ (N + 1) := by
          have hc : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
          rw [← hc, Real.exp_nat_mul, Real.exp_log zero_lt_two]
        rwa [hpow] at hexp
      have hN_le : (N : ℝ) ≤ (Real.log 2 + Real.log R) / Real.log 2 := by
        have hnn : 0 ≤ Real.log (2 * R) / Real.log 2 :=
          div_nonneg (Real.log_nonneg (by linarith)) hlog2.le
        have h1 : (N : ℝ) ≤ Real.log (2 * R) / Real.log 2 := Nat.floor_le hnn
        rwa [Real.log_mul two_ne_zero hRpos.ne'] at h1
      have hcov' : Metric.closedBall (0 : Space n) (2 * R) ⊆
          Metric.closedBall (0 : Space n) 1 ∪
            ⋃ j ∈ Finset.range (N + 1),
              Metric.closedBall (0 : Space n) ((2 : ℝ) ^ (j + 1)) \
                Metric.ball (0 : Space n) ((2 : ℝ) ^ j) := by
        intro ξ hξ
        rw [mem_closedBall_zero_iff] at hξ
        by_cases h1 : ‖ξ‖ ≤ 1
        · exact Or.inl (by rwa [mem_closedBall_zero_iff])
        · push_neg at h1
          right
          let j : ℕ := Nat.floor (Real.log ‖ξ‖ / Real.log 2)
          have hlogξ : 0 ≤ Real.log ‖ξ‖ / Real.log 2 :=
            div_nonneg (Real.log_nonneg h1.le) hlog2.le
          have hj_le : (j : ℝ) ≤ Real.log ‖ξ‖ / Real.log 2 := Nat.floor_le hlogξ
          have hj_lt : Real.log ‖ξ‖ / Real.log 2 < (j : ℝ) + 1 := Nat.lt_floor_add_one _
          have hj_lt_N : j < N + 1 := by
            have hle_log : Real.log ‖ξ‖ ≤ Real.log (2 * R) :=
              Real.log_le_log (lt_trans zero_lt_one h1) hξ
            have hfl : j ≤ N := Nat.floor_mono (div_le_div_of_nonneg_right hle_log hlog2.le)
            omega
          refine mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr hj_lt_N, ?_⟩
          rw [Set.mem_sdiff, mem_closedBall_zero_iff, Metric.mem_ball, dist_zero_right, not_lt]
          constructor
          · have hlt' : Real.log ‖ξ‖ < ((j : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2).mp hj_lt
            have hexp := (Real.exp_lt_exp.mpr hlt').le
            rw [Real.exp_log (lt_trans zero_lt_one h1)] at hexp
            have hpow : Real.exp (((j : ℝ) + 1) * Real.log 2) = (2 : ℝ) ^ (j + 1) := by
              have hc : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
              rw [← hc, Real.exp_nat_mul, Real.exp_log zero_lt_two]
            rwa [hpow] at hexp
          · have hle' : (j : ℝ) * Real.log 2 ≤ Real.log ‖ξ‖ := (le_div_iff₀ hlog2).mp hj_le
            have hexp := Real.exp_le_exp.mpr hle'
            rw [Real.exp_log (lt_trans zero_lt_one h1)] at hexp
            have hpow : Real.exp ((j : ℝ) * Real.log 2) = (2 : ℝ) ^ j := by
              rw [Real.exp_nat_mul, Real.exp_log zero_lt_two]
            rwa [hpow] at hexp
      let f : Space n → ℝ := fun ξ => (1 + ‖ξ‖) ^ ((k : ℝ) - (m : ℝ))
      have hf_eq : ∀ ξ : Space n, f ξ = ((1 + ‖ξ‖) ^ n)⁻¹ := by
        intro ξ
        have hexp : (k : ℝ) - (m : ℝ) = -(n : ℝ) := by rw [heq]; push_cast; ring
        dsimp only [f]
        rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast]
      have hf_nn : ∀ ξ : Space n, 0 ≤ f ξ := fun ξ => by rw [hf_eq]; positivity
      have hf_cont : Continuous f := by
        have : f = fun ξ : Space n => ((1 + ‖ξ‖) ^ n)⁻¹ := funext hf_eq
        rw [this]
        exact (continuous_const.add continuous_norm |>.pow n).inv₀ (fun ξ =>
          pow_ne_zero n (by dsimp; linarith [norm_nonneg ξ]))
      have hf_int_shells : IntegrableOn f
          (⋃ j ∈ Finset.range (N + 1),
            Metric.closedBall (0 : Space n) ((2 : ℝ) ^ (j + 1)) \
              Metric.ball (0 : Space n) ((2 : ℝ) ^ j)) volume := by
        rw [integrableOn_finset_iUnion]
        intro j _
        exact (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 _)).mono_set
          sdiff_subset
      have hf_int_big : IntegrableOn f
          (Metric.closedBall (0 : Space n) 1 ∪
            ⋃ j ∈ Finset.range (N + 1),
              Metric.closedBall (0 : Space n) ((2 : ℝ) ^ (j + 1)) \
                Metric.ball (0 : Space n) ((2 : ℝ) ^ j)) volume :=
        IntegrableOn.union
          (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1)) hf_int_shells
      have h_step1 : ∫ ξ in Metric.closedBall (0 : Space n) (2 * R), f ξ ∂volume ≤
          (∫ ξ in Metric.closedBall (0 : Space n) 1, f ξ ∂volume) +
            ∑ j ∈ Finset.range (N + 1),
              ∫ ξ in Metric.closedBall (0 : Space n) ((2 : ℝ) ^ (j + 1)) \
                Metric.ball (0 : Space n) ((2 : ℝ) ^ j), f ξ ∂volume := by
        have hmono : ∫ ξ in Metric.closedBall (0 : Space n) (2 * R), f ξ ∂volume ≤
            ∫ ξ in Metric.closedBall (0 : Space n) 1 ∪
              ⋃ j ∈ Finset.range (N + 1),
                Metric.closedBall (0 : Space n) ((2 : ℝ) ^ (j + 1)) \
                  Metric.ball (0 : Space n) ((2 : ℝ) ^ j), f ξ ∂volume :=
          setIntegral_mono_set hf_int_big (Eventually.of_forall hf_nn) (Eventually.of_forall hcov')
        refine hmono.trans ?_
        let A : Set (Space n) := Metric.closedBall (0 : Space n) 1
        let B : Set (Space n) := ⋃ j ∈ Finset.range (N + 1),
          Metric.closedBall (0 : Space n) ((2 : ℝ) ^ (j + 1)) \
            Metric.ball (0 : Space n) ((2 : ℝ) ^ j)
        have hB_meas : MeasurableSet B :=
          Finset.measurableSet_biUnion _ fun _ _ => measurableSet_closedBall.diff measurableSet_ball
        have hunion : ∫ ξ in A ∪ B, f ξ ∂volume ≤
            (∫ ξ in A, f ξ ∂volume) + ∫ ξ in B, f ξ ∂volume := by
          rw [← Set.union_sdiff_self, setIntegral_union disjoint_sdiff_self_right
            (hB_meas.diff measurableSet_closedBall)
            (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1))
            (hf_int_shells.mono_set sdiff_subset)]
          exact add_le_add le_rfl (setIntegral_mono_set hf_int_shells
            (Eventually.of_forall hf_nn) (Eventually.of_forall sdiff_subset))
        refine hunion.trans (add_le_add le_rfl ?_)
        let shell : ℕ → Set (Space n) := fun j =>
          Metric.closedBall (0 : Space n) ((2 : ℝ) ^ (j + 1)) \
            Metric.ball (0 : Space n) ((2 : ℝ) ^ j)
        have hbiUnion_le : ∀ s : Finset ℕ,
            ∫ ξ in ⋃ j ∈ s, shell j, f ξ ∂volume ≤
              ∑ j ∈ s, ∫ ξ in shell j, f ξ ∂volume := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
            have hSa_m : MeasurableSet (shell a) := measurableSet_closedBall.diff measurableSet_ball
            have hSs_m : MeasurableSet (⋃ j ∈ s, shell j) :=
              Finset.measurableSet_biUnion _ fun _ _ => measurableSet_closedBall.diff measurableSet_ball
            have hSa_i : IntegrableOn f (shell a) volume :=
              (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 _)).mono_set sdiff_subset
            have hSs_i : IntegrableOn f (⋃ j ∈ s, shell j) volume := by
              rw [integrableOn_finset_iUnion]
              intro j _
              exact (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 _)).mono_set sdiff_subset
            rw [← Set.union_sdiff_self, setIntegral_union disjoint_sdiff_self_right
              (hSs_m.diff hSa_m) hSa_i (hSs_i.mono_set sdiff_subset)]
            exact add_le_add le_rfl ((setIntegral_mono_set hSs_i
              (Eventually.of_forall hf_nn) (Eventually.of_forall sdiff_subset)).trans ih)
        exact hbiUnion_le (Finset.range (N + 1))
      have h_b1 : ∫ ξ in Metric.closedBall (0 : Space n) 1, f ξ ∂volume ≤ v1 := by
        calc ∫ ξ in Metric.closedBall (0 : Space n) 1, f ξ ∂volume
            ≤ ∫ _ in Metric.closedBall (0 : Space n) 1, (1 : ℝ) ∂volume := by
              refine setIntegral_mono_on
                (hf_cont.continuousOn.integrableOn_compact (isCompact_closedBall 0 1))
                (integrableOn_const (hs := measure_closedBall_lt_top.ne))
                measurableSet_closedBall fun ξ _ => ?_
              rw [hf_eq]
              exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg ξ]))
          _ = v1 := by
              rw [setIntegral_const, smul_eq_mul, mul_one,
                Measure.addHaar_real_closedBall volume (0 : Space n) zero_le_one,
                one_pow, one_mul]
      have h_shell : ∀ j : ℕ,
          ∫ ξ in Metric.closedBall (0 : Space n) ((2 : ℝ) ^ (j + 1)) \
              Metric.ball (0 : Space n) ((2 : ℝ) ^ j), f ξ ∂volume ≤ (2 : ℝ) ^ n * v1 := by
        intro j
        calc ∫ ξ in Metric.closedBall (0 : Space n) ((2 : ℝ) ^ (j + 1)) \
                Metric.ball (0 : Space n) ((2 : ℝ) ^ j), f ξ ∂volume
            ≤ ∫ _ in Metric.closedBall (0 : Space n) ((2 : ℝ) ^ (j + 1)) \
                Metric.ball (0 : Space n) ((2 : ℝ) ^ j), (((2 : ℝ) ^ j) ^ n)⁻¹ ∂volume := by
              refine setIntegral_mono_on
                ((hf_cont.continuousOn.integrableOn_compact
                  (isCompact_closedBall 0 _)).mono_set diff_subset)
                (integrableOn_const (hs := (lt_of_le_of_lt (measure_mono diff_subset)
                  measure_closedBall_lt_top).ne))
                (measurableSet_closedBall.diff measurableSet_ball) fun ξ hξ => ?_
              rw [mem_diff, Metric.mem_ball, dist_zero_right, not_lt] at hξ
              rw [hf_eq]
              gcongr
              linarith
          _ = (volume : Measure (Space n)).real
                (Metric.closedBall (0 : Space n) ((2 : ℝ) ^ (j + 1)) \
                  Metric.ball (0 : Space n) ((2 : ℝ) ^ j)) * (((2 : ℝ) ^ j) ^ n)⁻¹ := by
              rw [setIntegral_const, smul_eq_mul]
          _ ≤ (volume : Measure (Space n)).real
                (Metric.closedBall (0 : Space n) ((2 : ℝ) ^ (j + 1))) *
                (((2 : ℝ) ^ j) ^ n)⁻¹ :=
              mul_le_mul_of_nonneg_right
                (measureReal_mono Set.sdiff_subset measure_closedBall_lt_top.ne) (by positivity)
          _ = (2 : ℝ) ^ n * v1 := by
              rw [Measure.addHaar_real_closedBall volume (0 : Space n) (by positivity),
                finrank_space, pow_succ, mul_pow]
              field_simp
              ring
      calc ∫ ξ in Metric.closedBall (0 : Space n) (2 * R), f ξ ∂volume
          ≤ v1 + ∑ _j ∈ Finset.range (N + 1), (2 : ℝ) ^ n * v1 :=
            h_step1.trans (add_le_add h_b1 (Finset.sum_le_sum fun j _ => h_shell j))
        _ = v1 + ((N : ℝ) + 1) * ((2 : ℝ) ^ n * v1) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 : ℝ) ^ n * v1 + ((Real.log 2 + Real.log R) / Real.log 2 + 1) *
              ((2 : ℝ) ^ n * v1) := by
            have h12n : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ one_le_two
            have hv : v1 ≤ (2 : ℝ) ^ n * v1 := by nlinarith
            gcongr
        _ = (2 : ℝ) ^ n * v1 * (3 + Real.log R / Real.log 2) := by
            have hne : Real.log 2 ≠ 0 := hlog2.ne'
            field_simp
            ring
        _ ≤ (2 : ℝ) ^ n * v1 * (3 + 1 / Real.log 2) * (1 + Real.log R) := by
            have hlr : 0 ≤ Real.log R := Real.log_nonneg hR
            have hdiv : Real.log R / Real.log 2 = (1 / Real.log 2) * Real.log R := by ring
            rw [hdiv]
            have hbound : 3 + (1 / Real.log 2) * Real.log R ≤
                (3 + 1 / Real.log 2) * (1 + Real.log R) := by
              have : 0 ≤ 3 * Real.log R + 1 / Real.log 2 := by positivity
              linarith
            calc (2 : ℝ) ^ n * v1 * (3 + 1 / Real.log 2 * Real.log R)
                ≤ (2 : ℝ) ^ n * v1 * ((3 + 1 / Real.log 2) * (1 + Real.log R)) :=
                  mul_le_mul_of_nonneg_left hbound (by positivity)
              _ = (2 : ℝ) ^ n * v1 * (3 + 1 / Real.log 2) * (1 + Real.log R) := by ring
        _ ≤ C * (1 + Real.log R) := by
            have hlr : 0 ≤ 1 + Real.log R := by linarith [Real.log_nonneg hR]
            gcongr
            dsimp only [C]; linarith
    · -- Regime 3: m > n + k, integrable over all of Space n!
      have hgt : n + k < m := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
      have hsub_gt : n < m - k := by omega
      have hint : Integrable (fun ξ : Space n => ((1 + ‖ξ‖) ^ (m - k))⁻¹) volume :=
        integrable_one_add_norm_pow hsub_gt
      let C : ℝ := (∫ ξ : Space n, ((1 + ‖ξ‖) ^ (m - k))⁻¹ ∂volume) + 1
      have hC : 0 < C := by
        have hnn : 0 ≤ ∫ ξ : Space n, ((1 + ‖ξ‖) ^ (m - k))⁻¹ ∂volume :=
          integral_nonneg fun _ => by positivity
        positivity
      refine ⟨C, hC, fun R _ => ?_⟩
      have hloc : localBound m (n + k) R⁻¹ = 1 := by
        simp only [localBound, if_neg hlt, if_neg heq]
      rw [hloc, mul_one]
      have heq_f : (fun ξ : Space n => (1 + ‖ξ‖) ^ ((k : ℝ) - (m : ℝ))) =
          fun ξ : Space n => ((1 + ‖ξ‖) ^ (m - k))⁻¹ := by
        ext ξ
        have hkm : k ≤ m := by omega
        have hexp : (k : ℝ) - (m : ℝ) = -((m - k : ℕ) : ℝ) := by
          rw [Nat.cast_sub hkm]; ring
        rw [hexp, Real.rpow_neg (by positivity), Real.rpow_natCast]
      rw [heq_f]
      calc ∫ ξ in Metric.closedBall (0 : Space n) (2 * R), ((1 + ‖ξ‖) ^ (m - k))⁻¹ ∂volume
          ≤ ∫ ξ : Space n, ((1 + ‖ξ‖) ^ (m - k))⁻¹ ∂volume :=
            setIntegral_le_integral hint (Eventually.of_forall fun _ => by positivity)
        _ ≤ C := by dsimp only [C]; linarith

/-- Local integrability of `localBound m n ‖x‖` on the unit closed ball for `0 < n`, `0 < m`. -/
private lemma integrableOn_localBound_closedBall {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    IntegrableOn (fun x : Space n => localBound m n ‖x‖) (Metric.closedBall 0 1) volume := by
  by_cases hlt : m < n
  · have heq : ∀ x : Space n, localBound m n ‖x‖ = ‖x‖ ^ (-(((n : ℝ) - (m : ℝ)))) := by
      intro x
      simp only [localBound, if_pos hlt]
      congr 1; ring
    simp_rw [heq]
    have hs0 : 0 < (n : ℝ) - (m : ℝ) := sub_pos.mpr (by exact_mod_cast hlt)
    have hsn : (n : ℝ) - (m : ℝ) < (n : ℝ) := by
      have hm' : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      linarith
    exact integrableOn_norm_rpow_neg_closedBall hn hs0 hsn
  · by_cases heq : m = n
    · have hhalf : IntegrableOn (fun x : Space n => ‖x‖ ^ (-(1 / 2 : ℝ)))
          (Metric.closedBall 0 1) volume := by
        refine integrableOn_norm_rpow_neg_closedBall hn (by norm_num) ?_
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hmeas : AEStronglyMeasurable (fun x : Space n => localBound m n ‖x‖)
          (volume.restrict (Metric.closedBall 0 1)) := by
        have : (fun x : Space n => localBound m n ‖x‖) = fun x => 1 + |Real.log ‖x‖| := by
          ext x; simp [localBound, if_neg hlt, if_pos heq]
        rw [this]
        exact (measurable_const.add
          (continuous_abs.measurable.comp (Real.measurable_log.comp continuous_norm.measurable))).aestronglyMeasurable
      refine (hhalf.const_mul 3).mono' hmeas ?_
      have h0ae : ∀ᵐ x ∂(volume.restrict (Metric.closedBall (0 : Space n) 1)),
          x ∈ Metric.closedBall (0 : Space n) 1 ∧ x ≠ 0 := by
        have h1 : ∀ᵐ x ∂(volume.restrict (Metric.closedBall (0 : Space n) 1)),
            x ∈ Metric.closedBall (0 : Space n) 1 :=
          ae_restrict_mem measurableSet_closedBall
        have h2 : ∀ᵐ x ∂(volume.restrict (Metric.closedBall (0 : Space n) 1)), x ≠ 0 := by
          rw [ae_restrict_iff' measurableSet_closedBall]
          have : ({0} : Set (Space n))ᶜ ∈ ae (volume : Measure (Space n)) := by
            rw [mem_ae_iff, compl_compl]
            exact measure_singleton_zero hn
          filter_upwards [this] with x hx _
          exact hx
        exact h1.and h2
      filter_upwards [h0ae] with x ⟨hx1, hx0⟩
      rw [mem_closedBall_zero_iff] at hx1
      have hxp : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hlb : localBound m n ‖x‖ = 1 + |Real.log ‖x‖| := by
        simp [localBound, if_neg hlt, if_pos heq]
      rw [hlb, Real.norm_of_nonneg (by positivity)]
      have hlog_neg : Real.log ‖x‖ ≤ 0 := Real.log_nonpos hxp.le hx1
      rw [abs_of_nonpos hlog_neg]
      have hpow_ge : 1 ≤ ‖x‖ ^ (-(1 / 2 : ℝ)) :=
        Real.one_le_rpow_of_pos_of_le_one_of_nonpos hxp hx1 (by norm_num)
      have hlog_le : -Real.log ‖x‖ ≤ 2 * ‖x‖ ^ (-(1 / 2 : ℝ)) := by
        have ht : 0 < ‖x‖ ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hxp _
        have hln : Real.log (‖x‖ ^ (-(1 / 2 : ℝ))) ≤ ‖x‖ ^ (-(1 / 2 : ℝ)) :=
          (Real.log_le_sub_one_of_pos ht).trans (by linarith)
        rw [Real.log_rpow hxp] at hln
        linarith
      linarith
    · have : (fun x : Space n => localBound m n ‖x‖) = fun _ => (1 : ℝ) := by
        ext x; simp [localBound, if_neg hlt, if_neg heq]
      rw [this]
      exact integrableOn_const (hs := measure_closedBall_lt_top.ne)

/-- Scaling stability of `localBound m d (a * r)` for fixed `0 < a ≤ 1` and `0 < r ≤ 1`. -/
private lemma localBound_mul_le (m d : ℕ) {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 →
      localBound m d (a * r) ≤ C * localBound m d r := by
  by_cases hlt : m < d
  · refine ⟨a ^ ((m : ℝ) - (d : ℝ)), Real.rpow_pos_of_pos ha0 _, fun r hr _ => ?_⟩
    simp only [localBound, if_pos hlt]
    rw [Real.mul_rpow ha0.le hr.le]
  · by_cases heq : m = d
    · refine ⟨1 + |Real.log a|, by positivity, fun r hr _ => ?_⟩
      simp only [localBound, if_neg hlt, if_pos heq]
      rw [Real.log_mul ha0.ne' hr.ne']
      have htri : |Real.log a + Real.log r| ≤ |Real.log a| + |Real.log r| := abs_add_le _ _
      have hnn : 0 ≤ |Real.log a| * |Real.log r| := by positivity
      nlinarith
    · refine ⟨1, zero_lt_one, fun _ _ _ => ?_⟩
      simp [localBound, if_neg hlt, if_neg heq]

/-!
## Section 2: Polynomial derivative bounds and the universal reciprocal Leibniz lemma
-/

/-- Helper: derivatives of order `≥ 2` of a continuous linear map vanish identically. -/
private lemma iteratedFDeriv_clm_eq_zero {n : ℕ} (L : Space n →L[ℝ] ℂ) {r : ℕ} (hr : 2 ≤ r)
    (ξ : Space n) : iteratedFDeriv ℝ r L ξ = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [← norm_eq_zero, ← norm_iteratedFDeriv_fderiv]
  have hf : fderiv ℝ L = fun _ => L := by
    ext x v
    simp [L.fderiv]
  rw [hf, iteratedFDeriv_succ_const, Pi.zero_apply, norm_zero]

private lemma norm_iteratedFDeriv_clm_one {n : ℕ} (L : Space n →L[ℝ] ℂ) (ξ : Space n) :
    ‖iteratedFDeriv ℝ 1 L ξ‖ = ‖L‖ := by
  rw [← norm_iteratedFDeriv_fderiv]
  simp [L.fderiv]

/-- Product of `d` continuous linear functionals `L t : Space n →L[ℝ] ℂ` with `‖L t‖ ≤ 1`:
smooth, zero derivatives of order `> d`, and `‖D^r f ξ‖ ≤ C * ‖ξ‖ ^ (d - r)` for `r ≤ d`. -/
private lemma prod_clm_deriv_bounds {n : ℕ} :
    ∀ (d : ℕ) (L : Fin d → Space n →L[ℝ] ℂ), (∀ t, ‖L t‖ ≤ 1) →
      ContDiff ℝ ∞ (fun ξ : Space n => ∏ t : Fin d, L t ξ) ∧
      (∀ r : ℕ, d < r → ∀ ξ : Space n,
        iteratedFDeriv ℝ r (fun ξ : Space n => ∏ t : Fin d, L t ξ) ξ = 0) ∧
      (∀ r : ℕ, r ≤ d → ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Space n,
        ‖iteratedFDeriv ℝ r (fun ξ : Space n => ∏ t : Fin d, L t ξ) ξ‖ ≤ C * ‖ξ‖ ^ (d - r)) := by
  intro d
  induction d with
  | zero =>
    intro L _
    have hfun : (fun ξ : Space n => ∏ t : Fin 0, L t ξ) = fun _ => (1 : ℂ) := by
      ext ξ; simp
    rw [hfun]
    refine ⟨contDiff_const, fun r hr ξ => ?_, fun r hr => ?_⟩
    · rw [iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hr), Pi.zero_apply]
    · have hr0 : r = 0 := Nat.le_zero.mp hr
      subst hr0
      refine ⟨1, zero_le_one, fun ξ => ?_⟩
      simp
  | succ d ih =>
    intro L hL
    let h : Space n → ℂ := fun ξ => ∏ t : Fin d, L t.succ ξ
    have h_eq : (fun ξ : Space n => ∏ t : Fin (d + 1), L t ξ) = fun ξ => L 0 ξ * h ξ := by
      ext ξ; exact Fin.prod_univ_succ fun t => L t ξ
    obtain ⟨hh_smooth, hh_zero, hh_bound⟩ := ih (fun t => L t.succ) (fun t => hL t.succ)
    have hL0_smooth : ContDiff ℝ ∞ (L 0) := (L 0).contDiff
    have h_smooth : ContDiff ℝ ∞ (fun ξ : Space n => L 0 ξ * h ξ) := hL0_smooth.mul hh_smooth
    rw [h_eq]
    refine ⟨h_smooth, ?_, ?_⟩
    · intro r hr ξ
      rw [← norm_eq_zero]
      have hle := norm_iteratedFDeriv_mul_le hL0_smooth hh_smooth ξ (natCast_le_infty r)
      have hsum0 : (∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i (L 0) ξ‖ * ‖iteratedFDeriv ℝ (r - i) h ξ‖) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : 2 ≤ i
        · rw [iteratedFDeriv_clm_eq_zero (L 0) hi ξ, norm_zero, mul_zero, zero_mul]
        · have hri : d < r - i := by omega
          rw [hh_zero (r - i) hri ξ, norm_zero, mul_zero]
      exact le_antisymm (hle.trans_eq hsum0) (norm_nonneg _)
    · intro r hr
      have h_i0 : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ ξ : Space n,
          ‖iteratedFDeriv ℝ 0 (L 0) ξ‖ * ‖iteratedFDeriv ℝ r h ξ‖ ≤
            C0 * ‖ξ‖ ^ (d + 1 - r) := by
        by_cases hrd : r ≤ d
        · obtain ⟨C0, hC0, hbd0⟩ := hh_bound r hrd
          refine ⟨C0, hC0, fun ξ => ?_⟩
          rw [norm_iteratedFDeriv_zero]
          have hL0x : ‖L 0 ξ‖ ≤ ‖ξ‖ :=
            ((L 0).le_opNorm ξ).trans (by simpa using mul_le_mul_of_nonneg_right (hL 0) (norm_nonneg ξ))
          have hexp : 1 + (d - r) = d + 1 - r := by omega
          calc ‖L 0 ξ‖ * ‖iteratedFDeriv ℝ r h ξ‖
              ≤ ‖ξ‖ * (C0 * ‖ξ‖ ^ (d - r)) := mul_le_mul hL0x (hbd0 ξ) (norm_nonneg _) (norm_nonneg _)
            _ = C0 * (‖ξ‖ ^ 1 * ‖ξ‖ ^ (d - r)) := by ring
            _ = C0 * ‖ξ‖ ^ (d + 1 - r) := by rw [← pow_add, hexp]
        · refine ⟨0, le_rfl, fun ξ => ?_⟩
          rw [hh_zero r (by omega) ξ, norm_zero, mul_zero, zero_mul]
      have h_i1 : ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ ξ : Space n,
          (r : ℝ) * ‖iteratedFDeriv ℝ 1 (L 0) ξ‖ * ‖iteratedFDeriv ℝ (r - 1) h ξ‖ ≤
            C1 * ‖ξ‖ ^ (d + 1 - r) := by
        by_cases hr0 : r = 0
        · subst hr0
          refine ⟨0, le_rfl, fun ξ => ?_⟩
          simp
        · have hr1 : r - 1 ≤ d := by omega
          obtain ⟨C1, hC1, hbd1⟩ := hh_bound (r - 1) hr1
          refine ⟨(r : ℝ) * C1, by positivity, fun ξ => ?_⟩
          rw [norm_iteratedFDeriv_clm_one]
          have hexp : d - (r - 1) = d + 1 - r := by omega
          rw [hexp] at hbd1
          calc (r : ℝ) * ‖L 0‖ * ‖iteratedFDeriv ℝ (r - 1) h ξ‖
              ≤ (r : ℝ) * 1 * (C1 * ‖ξ‖ ^ (d + 1 - r)) := by
                have h1 : (r : ℝ) * ‖L 0‖ ≤ (r : ℝ) * 1 :=
                  mul_le_mul_of_nonneg_left (hL 0) (Nat.cast_nonneg r)
                exact mul_le_mul h1 (hbd1 ξ) (norm_nonneg _) (by positivity)
            _ = (r : ℝ) * C1 * ‖ξ‖ ^ (d + 1 - r) := by ring
      obtain ⟨C0, hC0, hb0⟩ := h_i0
      obtain ⟨C1, hC1, hb1⟩ := h_i1
      refine ⟨C0 + C1, add_nonneg hC0 hC1, fun ξ => ?_⟩
      refine (norm_iteratedFDeriv_mul_le hL0_smooth hh_smooth ξ (natCast_le_infty r)).trans ?_
      by_cases hr0 : r = 0
      · subst hr0
        simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_self,
          Nat.cast_one, one_mul, Nat.sub_zero]
        have h0 := hb0 ξ
        simp only [Nat.sub_zero] at h0
        have hnn : 0 ≤ C1 * ‖ξ‖ ^ (d + 1) := by positivity
        linarith
      · have hsplit :
            (∑ i ∈ Finset.range (r + 1),
              (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i (L 0) ξ‖ * ‖iteratedFDeriv ℝ (r - i) h ξ‖) =
            ‖iteratedFDeriv ℝ 0 (L 0) ξ‖ * ‖iteratedFDeriv ℝ r h ξ‖ +
              (r : ℝ) * ‖iteratedFDeriv ℝ 1 (L 0) ξ‖ * ‖iteratedFDeriv ℝ (r - 1) h ξ‖ := by
          have hsum_eq :
              (∑ i ∈ Finset.range (r + 1),
                (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i (L 0) ξ‖ *
                  ‖iteratedFDeriv ℝ (r - i) h ξ‖) =
              ∑ i ∈ ({0, 1} : Finset ℕ),
                (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i (L 0) ξ‖ *
                  ‖iteratedFDeriv ℝ (r - i) h ξ‖ := by
            refine (Finset.sum_subset ?_ ?_).symm
            · intro i hi
              simp only [Finset.mem_insert, Finset.mem_singleton] at hi
              simp only [Finset.mem_range]
              omega
            · intro i _ hi
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
              rw [iteratedFDeriv_clm_eq_zero (L 0) (by omega) ξ, norm_zero, mul_zero, zero_mul]
          rw [hsum_eq, Finset.sum_pair (by decide)]
          simp [Nat.choose_zero_right, Nat.choose_one_right]
        rw [hsplit]
        linarith [hb0 ξ, hb1 ξ]

private lemma sum_range_eq_sum_fin {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    ∑ i ∈ Finset.range n, f i = ∑ i : Fin n, f i.1 := by
  rw [Finset.sum_fin_eq_sum_range (fun i : Fin n => f i.1)]
  exact Finset.sum_congr rfl fun i hi => by simp [Finset.mem_range.mp hi]

private lemma norm_iteratedFDeriv_congr_order {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {k₁ k₂ : ℕ} (h : k₁ = k₂) (f : E → F) (x : E) :
    ‖iteratedFDeriv ℝ k₁ f x‖ = ‖iteratedFDeriv ℝ k₂ f x‖ := by
  subst h; rfl

/-- Helper: complex coordinate projection `ξ ↦ (ξ j : ℂ)` as a continuous linear map of norm `≤ 1`. -/
private def coordCLM {n : ℕ} (j : Fin n) : Space n →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp ((innerSL ℝ) (basisVec j))

private lemma coordCLM_apply {n : ℕ} (j : Fin n) (ξ : Space n) :
    coordCLM j ξ = (ξ j : ℂ) := by
  simp [coordCLM, inner_basisVec_left]

private lemma norm_coordCLM_le_one {n : ℕ} (j : Fin n) : ‖coordCLM j‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ => ?_
  rw [coordCLM_apply, Complex.norm_real, Real.norm_eq_abs, one_mul, ← inner_basisVec_left]
  calc |⟪basisVec j, ξ⟫_ℝ| ≤ ‖basisVec j‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
    _ = ‖ξ‖ := by rw [norm_basisVec, one_mul]

/-- Any monomial `∏ j, (ξ j : ℂ) ^ (e j)` is a product of `∑ j, e j` copies of `coordCLM`. -/
private lemma monomial_deriv_bounds {n : ℕ} (e : Fin n →₀ ℕ) :
    let d := e.sum fun _ k => k
    let f : Space n → ℂ := fun ξ => ∏ j : Fin n, (ξ j : ℂ) ^ (e j)
    ContDiff ℝ ∞ f ∧
    (∀ r : ℕ, d < r → ∀ ξ : Space n, iteratedFDeriv ℝ r f ξ = 0) ∧
    (∀ r : ℕ, r ≤ d → ∃ C : ℝ, 0 ≤ C ∧ ∀ ξ : Space n,
      ‖iteratedFDeriv ℝ r f ξ‖ ≤ C * ‖ξ‖ ^ (d - r)) := by
  intro d f
  -- Build a list of `d` indices containing `j` with multiplicity `e j`
  let l : List (Fin n) := (Finset.univ.toList).flatMap fun j => List.replicate (e j) j
  have hl_len : l.length = d := by
    dsimp only [l, d]
    rw [List.length_flatMap]
    simp only [List.length_replicate]
    have hsum : (List.map (fun a => e a) Finset.univ.toList).sum = ∑ j : Fin n, e j := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
      rfl
    rw [hsum]
    exact (Finsupp.sum_fintype e (fun _ k => k) (fun _ => rfl)).symm
  let L : Fin d → Space n →L[ℝ] ℂ := fun t => coordCLM (l.get (t.cast hl_len.symm))
  have hf_eq : f = fun ξ : Space n => ∏ t : Fin d, L t ξ := by
    ext ξ
    have h1 : (∏ t : Fin d, L t ξ) = (l.map fun j => (ξ j : ℂ)).prod := by
      have hget : (∏ t : Fin d, L t ξ) = ∏ t : Fin l.length, (ξ (l.get t) : ℂ) := by
        refine Fintype.prod_equiv (finCongr hl_len.symm) _ _ fun t => ?_
        dsimp only [L]
        rw [coordCLM_apply]
        rfl
      rw [hget, ← List.prod_ofFn]
      congr 1
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    rw [h1]
    dsimp only [l, f]
    have hprod_fm : ∀ xs : List (Fin n),
        ((xs.flatMap fun j => List.replicate (e j) j).map fun j => (ξ j : ℂ)).prod =
          (xs.map fun j => (ξ j : ℂ) ^ (e j)).prod := fun xs => by
      induction xs with
      | nil => simp
      | cons a tl ih =>
        simp [List.flatMap_cons, List.map_append, List.prod_append,
          List.map_replicate, List.prod_replicate, ih]
    rw [hprod_fm, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hf_eq]
  exact prod_clm_deriv_bounds d L (fun t => norm_coordCLM_le_one _)

/-- Smoothness and derivative bounds of the complexified denominator
`D(ξ) = lam - I * P(ξ)`. -/
private def denom {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (lam : ℝ) (ξ : Space n) : ℂ :=
  (lam : ℂ) - Complex.I * (polynomialValue P ξ : ℂ)

private lemma denom_deriv_bounds {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (lam : ℝ) :
    ContDiff ℝ ∞ (denom P lam) ∧
    (∀ r : ℕ, P.totalDegree < r → ∀ ξ : Space n, iteratedFDeriv ℝ r (denom P lam) ξ = 0) ∧
    (∀ r : ℕ, r ≤ P.totalDegree → ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : Space n,
      ‖iteratedFDeriv ℝ r (denom P lam) ξ‖ ≤ M * (1 + ‖ξ‖) ^ (P.totalDegree - r)) := by
  let m := P.totalDegree
  have hP_eq : (fun ξ : Space n => (polynomialValue P ξ : ℂ)) =
      fun ξ => ∑ e ∈ P.support, ((MvPolynomial.coeff e P : ℝ) : ℂ) * ∏ j : Fin n, (ξ j : ℂ) ^ (e j) := by
    ext ξ
    simp only [polynomialValue, MvPolynomial.eval_eq', Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_prod, Complex.ofReal_pow]
  have hD_eq : denom P lam =
      fun ξ => (lam : ℂ) + ∑ e ∈ P.support,
        (-Complex.I * ((MvPolynomial.coeff e P : ℝ) : ℂ)) • ∏ j : Fin n, (ξ j : ℂ) ^ (e j) := by
    ext ξ
    have hPξ := congrFun hP_eq ξ
    dsimp only [denom]
    rw [hPξ, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [smul_eq_mul]
    ring
  have hterm : ∀ e ∈ P.support,
      ContDiff ℝ ∞ (fun ξ : Space n => (-Complex.I * ((MvPolynomial.coeff e P : ℝ) : ℂ)) •
        ∏ j : Fin n, (ξ j : ℂ) ^ (e j)) ∧
      (∀ r : ℕ, m < r → ∀ ξ : Space n,
        iteratedFDeriv ℝ r (fun ξ : Space n => (-Complex.I * ((MvPolynomial.coeff e P : ℝ) : ℂ)) •
          ∏ j : Fin n, (ξ j : ℂ) ^ (e j)) ξ = 0) ∧
      (∀ r : ℕ, r ≤ m → ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : Space n,
        ‖iteratedFDeriv ℝ r (fun ξ : Space n => (-Complex.I * ((MvPolynomial.coeff e P : ℝ) : ℂ)) •
          ∏ j : Fin n, (ξ j : ℂ) ^ (e j)) ξ‖ ≤ M * (1 + ‖ξ‖) ^ (m - r)) := by
    intro e he
    have hde : (e.sum fun _ k => k) ≤ m := MvPolynomial.le_totalDegree he
    obtain ⟨hsm, hz, hbd⟩ := monomial_deriv_bounds e
    refine ⟨hsm.const_smul _, ?_, ?_⟩
    · intro r hr ξ
      rw [iteratedFDeriv_const_smul_apply' (hsm.of_le (natCast_le_infty r)).contDiffAt,
        hz r (lt_of_le_of_lt hde hr) ξ, smul_zero]
    · intro r hr
      by_cases hrd : r ≤ e.sum fun _ k => k
      · obtain ⟨C, hC, hCbd⟩ := hbd r hrd
        refine ⟨‖-Complex.I * ((MvPolynomial.coeff e P : ℝ) : ℂ)‖ * C, by positivity, fun ξ => ?_⟩
        rw [iteratedFDeriv_const_smul_apply' (hsm.of_le (natCast_le_infty r)).contDiffAt,
          norm_smul]
        have h1 : ‖ξ‖ ^ ((e.sum fun _ k => k) - r) ≤ (1 + ‖ξ‖) ^ (m - r) := by
          calc ‖ξ‖ ^ ((e.sum fun _ k => k) - r)
              ≤ (1 + ‖ξ‖) ^ ((e.sum fun _ k => k) - r) := by gcongr; linarith
            _ ≤ (1 + ‖ξ‖) ^ (m - r) :=
              pow_le_pow_right₀ (by linarith [norm_nonneg ξ]) (Nat.sub_le_sub_right hde r)
        calc ‖-Complex.I * ((MvPolynomial.coeff e P : ℝ) : ℂ)‖ * ‖iteratedFDeriv ℝ r _ ξ‖
            ≤ ‖-Complex.I * ((MvPolynomial.coeff e P : ℝ) : ℂ)‖ * (C * ‖ξ‖ ^ ((e.sum fun _ k => k) - r)) := by
              gcongr; exact hCbd ξ
          _ ≤ ‖-Complex.I * ((MvPolynomial.coeff e P : ℝ) : ℂ)‖ * (C * (1 + ‖ξ‖) ^ (m - r)) := by gcongr
          _ = ‖-Complex.I * ((MvPolynomial.coeff e P : ℝ) : ℂ)‖ * C * (1 + ‖ξ‖) ^ (m - r) := by ring
      · refine ⟨0, le_rfl, fun ξ => ?_⟩
        rw [iteratedFDeriv_const_smul_apply' (hsm.of_le (natCast_le_infty r)).contDiffAt,
          hz r (by omega) ξ, smul_zero, norm_zero, zero_mul]
  have hsum_sm : ContDiff ℝ ∞ (fun ξ : Space n => ∑ e ∈ P.support,
      (-Complex.I * ((MvPolynomial.coeff e P : ℝ) : ℂ)) • ∏ j : Fin n, (ξ j : ℂ) ^ (e j)) :=
    ContDiff.sum fun e he => (hterm e he).1
  rw [hD_eq]
  refine ⟨contDiff_const.add hsum_sm, ?_, ?_⟩
  · intro r hr ξ
    have hr0 : r ≠ 0 := by omega
    rw [fun_iteratedFDeriv_add_apply (contDiff_const.of_le (natCast_le_infty r)).contDiffAt
      (hsum_sm.of_le (natCast_le_infty r)).contDiffAt,
      iteratedFDeriv_const_of_ne hr0, Pi.zero_apply, zero_add,
      iteratedFDeriv_fun_sum_apply fun e he =>
        ((hterm e he).1.of_le (natCast_le_infty r)).contDiffAt]
    exact Finset.sum_eq_zero fun e he => (hterm e he).2.1 r hr ξ
  · intro r hr
    choose M hM hMbd using fun (e : P.support) => (hterm e.1 e.2).2.2 r hr
    refine ⟨‖(lam : ℂ)‖ + ∑ e : P.support, M e,
      add_nonneg (norm_nonneg _) (Finset.sum_nonneg fun e _ => hM e), fun ξ => ?_⟩
    rw [fun_iteratedFDeriv_add_apply (contDiff_const.of_le (natCast_le_infty r)).contDiffAt
      (hsum_sm.of_le (natCast_le_infty r)).contDiffAt,
      iteratedFDeriv_fun_sum_apply fun e he =>
        ((hterm e he).1.of_le (natCast_le_infty r)).contDiffAt]
    have hconst : ‖iteratedFDeriv ℝ r (fun _ : Space n => (lam : ℂ)) ξ‖ ≤
        ‖(lam : ℂ)‖ * (1 + ‖ξ‖) ^ (m - r) := by
      rcases eq_or_ne r 0 with rfl | hr0
      · rw [norm_iteratedFDeriv_zero]
        exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by linarith [norm_nonneg ξ]))
      · rw [iteratedFDeriv_const_of_ne hr0, Pi.zero_apply, norm_zero]
        positivity
    calc ‖iteratedFDeriv ℝ r (fun _ : Space n => (lam : ℂ)) ξ +
            ∑ e ∈ P.support, iteratedFDeriv ℝ r
              (fun η : Space n => (-Complex.I * ((MvPolynomial.coeff e P : ℝ) : ℂ)) •
                ∏ j : Fin n, (η j : ℂ) ^ (e j)) ξ‖
        ≤ ‖iteratedFDeriv ℝ r (fun _ : Space n => (lam : ℂ)) ξ‖ +
            ∑ e ∈ P.support, ‖iteratedFDeriv ℝ r
              (fun η : Space n => (-Complex.I * ((MvPolynomial.coeff e P : ℝ) : ℂ)) •
                ∏ j : Fin n, (η j : ℂ) ^ (e j)) ξ‖ :=
          (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
      _ ≤ ‖(lam : ℂ)‖ * (1 + ‖ξ‖) ^ (m - r) +
            ∑ e : P.support, M e * (1 + ‖ξ‖) ^ (m - r) := by
          refine add_le_add hconst ?_
          rw [← Finset.sum_attach P.support]
          exact Finset.sum_le_sum fun e _ => hMbd e ξ
      _ = (‖(lam : ℂ)‖ + ∑ e : P.support, M e) * (1 + ‖ξ‖) ^ (m - r) := by
          rw [← Finset.sum_mul, add_mul]

/-- Coercive lower bound `c₁ * (1 + ‖ξ‖) ^ m ≤ ‖denom P lam ξ‖` everywhere on `Space n`. -/
private lemma norm_denom_lower {n : ℕ} {P : MvPolynomial (Fin n) ℝ} (hP : StronglyElliptic P)
    {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ ξ : Space n, c₁ * (1 + ‖ξ‖) ^ P.totalDegree ≤ ‖denom P lam ξ‖ := by
  obtain ⟨_, c₀, R₀, hc₀, hR₀, hcoerc⟩ := hP
  let m := P.totalDegree
  let a1 : ℝ := |lam| / (1 + R₀) ^ m
  let a2 : ℝ := c₀ / (1 + R₀⁻¹) ^ m
  have ha1 : 0 < a1 := div_pos (abs_pos.mpr hlam) (by positivity)
  have ha2 : 0 < a2 := div_pos hc₀ (by positivity)
  refine ⟨min a1 a2, lt_min ha1 ha2, fun ξ => ?_⟩
  have hre : |lam| ≤ ‖denom P lam ξ‖ := by
    have h1 : (denom P lam ξ).re = lam := by simp [denom]
    simpa [h1] using Complex.abs_re_le_norm (denom P lam ξ)
  have him : |polynomialValue P ξ| ≤ ‖denom P lam ξ‖ := by
    have : (denom P lam ξ).im = -polynomialValue P ξ := by simp [denom]
    rw [← abs_neg, ← this]
    exact Complex.abs_im_le_norm (denom P lam ξ)
  by_cases hξ : ‖ξ‖ < R₀
  · calc min a1 a2 * (1 + ‖ξ‖) ^ m
        ≤ a1 * (1 + ‖ξ‖) ^ m := mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
      _ ≤ a1 * (1 + R₀) ^ m := by gcongr
      _ = |lam| := div_mul_cancel₀ _ (by positivity)
      _ ≤ ‖denom P lam ξ‖ := hre
  · push_neg at hξ
    have h1 : 1 + ‖ξ‖ ≤ (1 + R₀⁻¹) * ‖ξ‖ := by
      have : 1 ≤ R₀⁻¹ * ‖ξ‖ := (le_inv_mul_iff₀ hR₀).mpr (by linarith)
      linarith
    have hPpos : 0 ≤ c₀ * ‖ξ‖ ^ m := by positivity
    have hPge : c₀ * ‖ξ‖ ^ m ≤ ‖denom P lam ξ‖ :=
      (hcoerc ξ hξ).trans ((le_abs_self _).trans him)
    calc min a1 a2 * (1 + ‖ξ‖) ^ m
        ≤ a2 * (1 + ‖ξ‖) ^ m := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ a2 * ((1 + R₀⁻¹) * ‖ξ‖) ^ m := by gcongr
      _ = c₀ * ‖ξ‖ ^ m := by
          dsimp only [a2]
          rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (by positivity)]
      _ ≤ ‖denom P lam ξ‖ := hPge

/-- Universal reciprocal Leibniz bound on an open set `U`:
if `f * g = 1` on open `U`, `c * W(y)^d ≤ ‖f y‖`, and `‖D^r f y‖ ≤ M_r * W(y)^(d - r)`
(vanishing for `r > d`), then `‖D^r g y‖ ≤ C_r * (W(y)^(d + r))⁻¹` on `U`. -/
private lemma iteratedFDeriv_inv_bound {n d : ℕ} {U : Set (Space n)} (hU : IsOpen U)
    {W : Space n → ℝ} (hW : ∀ y ∈ U, 0 < W y)
    {f g : Space n → ℂ} (hf : ContDiffOn ℝ ∞ f U) (hg : ContDiffOn ℝ ∞ g U)
    (hfg : ∀ y ∈ U, f y * g y = 1)
    {c : ℝ} (hc : 0 < c) (hflow : ∀ y ∈ U, c * (W y) ^ d ≤ ‖f y‖)
    (hfzero : ∀ r : ℕ, d < r → ∀ y ∈ U, iteratedFDeriv ℝ r f y = 0)
    (hfup : ∀ r : ℕ, r ≤ d → ∃ M : ℝ, 0 ≤ M ∧ ∀ y ∈ U,
      ‖iteratedFDeriv ℝ r f y‖ ≤ M * (W y) ^ (d - r)) :
    ∀ r : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ y ∈ U,
      ‖iteratedFDeriv ℝ r g y‖ ≤ C * ((W y) ^ (d + r))⁻¹ := by
  have hU_ud : UniqueDiffOn ℝ U := hU.uniqueDiffOn
  -- First show `fderiv ℝ g y = -(g y * g y) • fderiv ℝ f y` for y ∈ U
  have hfderiv_g : ∀ y ∈ U, fderiv ℝ g y = (-(g y * g y)) • fderiv ℝ f y := by
    intro y hy
    have hfd : DifferentiableAt ℝ f y :=
      (hf.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hgd : DifferentiableAt ℝ g y :=
      (hg.contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hprod_eq : (fun z => f z * g z) =ᶠ[𝓝 y] fun _ => (1 : ℂ) :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hy, hfg⟩
    have h0 : fderiv ℝ (fun z => f z * g z) y = 0 := by
      rw [hprod_eq.fderiv_eq, fderiv_const_apply]
    rw [fderiv_fun_mul hfd hgd] at h0
    have hgy : g y * f y = 1 := by rw [mul_comm]; exact hfg y hy
    have h1 := congrArg (fun T : Space n →L[ℝ] ℂ => g y • T) h0
    have hzero : g y • (0 : Space n →L[ℝ] ℂ) = 0 := by ext v; simp
    simp only [smul_add, smul_smul, hgy, one_smul] at h1
    rw [hzero] at h1
    rw [eq_neg_of_add_eq_zero_left h1]
    ext v
    simp
  -- Strong induction on r
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    rcases r with _ | r
    · refine ⟨c⁻¹, inv_pos.mpr hc, fun y hy => ?_⟩
      rw [norm_iteratedFDeriv_zero, add_zero]
      have hfy : f y ≠ 0 := by
        intro h0
        have := hflow y hy
        rw [h0, norm_zero] at this
        have hpos : 0 < c * W y ^ d := mul_pos hc (pow_pos (hW y hy) d)
        linarith
      have hgy : g y = (f y)⁻¹ := eq_inv_of_mul_eq_one_right (hfg y hy)
      rw [hgy, norm_inv]
      have hinv : (‖f y‖)⁻¹ ≤ (c * W y ^ d)⁻¹ :=
        inv_anti₀ (mul_pos hc (pow_pos (hW y hy) d)) (hflow y hy)
      rwa [mul_inv] at hinv
    · -- Order r + 1: rewrite `iteratedFDeriv ℝ (r + 1) g y` via `iteratedFDeriv ℝ r (fderiv ℝ g) y`
      have hgsq : ∀ a ≤ r, ∃ A : ℝ, 0 ≤ A ∧ ∀ y ∈ U,
          ‖iteratedFDeriv ℝ a (fun z => -(g z * g z)) y‖ ≤ A * ((W y) ^ (2 * d + a))⁻¹ := by
        intro a ha
        choose C hC hCbd using fun (i : Fin (a + 1)) => ih i.1 (by omega)
        refine ⟨∑ i : Fin (a + 1), (a.choose i.1 : ℝ) * C i * C ⟨a - i.1, by omega⟩,
          Finset.sum_nonneg fun i _ => by
            have := hC i; have := hC ⟨a - i.1, by omega⟩; positivity,
          fun y hy => ?_⟩
        have hneg_eq : iteratedFDeriv ℝ a (fun z => -(g z * g z)) y =
            -(iteratedFDeriv ℝ a (fun z => g z * g z) y) := by
          change iteratedFDeriv ℝ a (-fun z => g z * g z) y = _
          exact iteratedFDeriv_neg_apply (𝕜 := ℝ) (i := a) (f := fun z => g z * g z) (x := y)
        rw [hneg_eq, norm_neg, ← iteratedFDerivWithin_of_isOpen a hU hy]
        refine (norm_iteratedFDerivWithin_mul_le hg hg hU_ud hy (natCast_le_infty a)).trans ?_
        rw [sum_range_eq_sum_fin]
        calc ∑ i : Fin (a + 1),
              (a.choose i.1 : ℝ) * ‖iteratedFDerivWithin ℝ i.1 g U y‖ *
                ‖iteratedFDerivWithin ℝ (a - i.1) g U y‖
            = ∑ i : Fin (a + 1),
              (a.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 g y‖ *
                ‖iteratedFDeriv ℝ (a - i.1) g y‖ := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [iteratedFDerivWithin_of_isOpen i.1 hU hy,
                iteratedFDerivWithin_of_isOpen (a - i.1) hU hy]
          _ ≤ ∑ i : Fin (a + 1),
              (a.choose i.1 : ℝ) * (C i * ((W y) ^ (d + i.1))⁻¹) *
                (C ⟨a - i.1, by omega⟩ * ((W y) ^ (d + (a - i.1)))⁻¹) := by
              refine Finset.sum_le_sum fun i _ => ?_
              have h1 := hCbd i y hy
              have h2 := hCbd ⟨a - i.1, by omega⟩ y hy
              have := hC i
              have := hW y hy
              gcongr
          _ = (∑ i : Fin (a + 1), (a.choose i.1 : ℝ) * C i * C ⟨a - i.1, by omega⟩) *
                ((W y) ^ (2 * d + a))⁻¹ := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              have hexp : (d + i.1) + (d + (a - i.1)) = 2 * d + a := by omega
              have hmul : ((W y) ^ (d + i.1))⁻¹ * ((W y) ^ (d + (a - i.1)))⁻¹ =
                  ((W y) ^ (2 * d + a))⁻¹ := by
                rw [← mul_inv, ← pow_add, hexp]
              calc (a.choose i.1 : ℝ) * (C i * ((W y) ^ (d + i.1))⁻¹) *
                    (C ⟨a - i.1, by omega⟩ * ((W y) ^ (d + (a - i.1)))⁻¹)
                  = (a.choose i.1 : ℝ) * C i * C ⟨a - i.1, by omega⟩ *
                      (((W y) ^ (d + i.1))⁻¹ * ((W y) ^ (d + (a - i.1)))⁻¹) := by ring
                _ = _ := by rw [hmul]
      choose A hA hAbd using fun (i : Fin (r + 1)) => hgsq i.1 (Nat.lt_succ_iff.mp i.2)
      have hfd_bound : ∀ i : Fin (r + 1), ∃ B : ℝ, 0 ≤ B ∧ ∀ y ∈ U,
          ‖iteratedFDeriv ℝ (r - i.1) (fderiv ℝ f) y‖ * ((W y) ^ (2 * d + i.1))⁻¹ ≤
            B * ((W y) ^ (d + (r + 1)))⁻¹ := by
        intro i
        by_cases hri : r - i.1 + 1 ≤ d
        · obtain ⟨M, hM, hMbd⟩ := hfup (r - i.1 + 1) hri
          refine ⟨M, hM, fun y hy => ?_⟩
          rw [norm_iteratedFDeriv_fderiv]
          have hWy : 0 < W y := hW y hy
          have hexp : (d - (r - i.1 + 1)) + (d + (r + 1)) = 2 * d + i.1 := by omega
          have hpow : (W y) ^ (d - (r - i.1 + 1)) * ((W y) ^ (2 * d + i.1))⁻¹ =
              ((W y) ^ (d + (r + 1)))⁻¹ := by
            rw [← hexp, pow_add, mul_inv, ← mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero _ hWy.ne'), one_mul]
          calc ‖iteratedFDeriv ℝ (r - i.1 + 1) f y‖ * ((W y) ^ (2 * d + i.1))⁻¹
              ≤ (M * (W y) ^ (d - (r - i.1 + 1))) * ((W y) ^ (2 * d + i.1))⁻¹ := by
                gcongr; exact hMbd y hy
            _ = M * ((W y) ^ (d - (r - i.1 + 1)) * ((W y) ^ (2 * d + i.1))⁻¹) := by ring
            _ = M * ((W y) ^ (d + (r + 1)))⁻¹ := by rw [hpow]
        · refine ⟨0, le_rfl, fun y hy => ?_⟩
          rw [norm_iteratedFDeriv_fderiv, hfzero (r - i.1 + 1) (by omega) y hy,
            norm_zero, zero_mul, zero_mul]
      choose B hB hBbd using hfd_bound
      let Ctot : ℝ := (∑ i : Fin (r + 1), (r.choose i.1 : ℝ) * A i * B i) + 1
      refine ⟨Ctot, by
        have hnn : 0 ≤ ∑ i : Fin (r + 1), (r.choose i.1 : ℝ) * A i * B i :=
          Finset.sum_nonneg fun i _ => by have := hA i; have := hB i; positivity
        linarith, fun y hy => ?_⟩
      rw [← norm_iteratedFDeriv_fderiv, ← iteratedFDerivWithin_of_isOpen r hU hy]
      have hcongr : iteratedFDerivWithin ℝ r (fderiv ℝ g) U y =
          iteratedFDerivWithin ℝ r (fun z => (-(g z * g z)) • fderiv ℝ f z) U y :=
        iteratedFDerivWithin_congr (fun z hz => hfderiv_g z hz) hy r
      rw [hcongr]
      have h1_sm : ContDiffOn ℝ ∞ (fun z => -(g z * g z)) U := (hg.mul hg).neg
      have h2_sm : ContDiffOn ℝ ∞ (fderiv ℝ f) U := by
        have h_eq_fd : EqOn (fderivWithin ℝ f U) (fderiv ℝ f) U := fun z hz =>
          fderivWithin_of_isOpen hU hz
        exact (hf.fderivWithin hU_ud (by simp)).congr h_eq_fd.symm
      refine (norm_iteratedFDerivWithin_smul_le h1_sm h2_sm hU_ud hy
        (natCast_le_infty r)).trans ?_
      rw [sum_range_eq_sum_fin]
      calc ∑ i : Fin (r + 1),
            (r.choose i.1 : ℝ) * ‖iteratedFDerivWithin ℝ i.1 (fun z => -(g z * g z)) U y‖ *
              ‖iteratedFDerivWithin ℝ (r - i.1) (fderiv ℝ f) U y‖
          = ∑ i : Fin (r + 1),
            (r.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 (fun z => -(g z * g z)) y‖ *
              ‖iteratedFDeriv ℝ (r - i.1) (fderiv ℝ f) y‖ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [iteratedFDerivWithin_of_isOpen i.1 hU hy,
              iteratedFDerivWithin_of_isOpen (r - i.1) hU hy]
        _ ≤ ∑ i : Fin (r + 1),
            (r.choose i.1 : ℝ) * (A i * ((W y) ^ (2 * d + i.1))⁻¹) *
              ‖iteratedFDeriv ℝ (r - i.1) (fderiv ℝ f) y‖ := by
            refine Finset.sum_le_sum fun i _ => ?_
            gcongr; exact hAbd i y hy
        _ = ∑ i : Fin (r + 1),
            (r.choose i.1 : ℝ) * A i *
              (‖iteratedFDeriv ℝ (r - i.1) (fderiv ℝ f) y‖ * ((W y) ^ (2 * d + i.1))⁻¹) := by
            refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i : Fin (r + 1),
            (r.choose i.1 : ℝ) * A i * (B i * ((W y) ^ (d + (r + 1)))⁻¹) := by
            refine Finset.sum_le_sum fun i _ => ?_
            exact mul_le_mul_of_nonneg_left (hBbd i y hy) (by have := hA i; positivity)
        _ = (∑ i : Fin (r + 1), (r.choose i.1 : ℝ) * A i * B i) *
              ((W y) ^ (d + (r + 1)))⁻¹ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ Ctot * ((W y) ^ (d + (r + 1)))⁻¹ := by
            have hWy : 0 ≤ ((W y) ^ (d + (r + 1)))⁻¹ := by
              have := hW y hy; positivity
            gcongr
            dsimp only [Ctot]; linarith

/-- Application 1: Smoothness and sharp symbol derivative decay for `resolventSymbol P lam`. -/
private lemma resolventSymbol_contDiff {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : StronglyElliptic P) {lam : ℝ} (hlam : lam ≠ 0) :
    ContDiff ℝ ∞ (resolventSymbol P lam) := by
  obtain ⟨c₁, hc₁, hlow⟩ := norm_denom_lower hP hlam
  have hD_ne : ∀ ξ : Space n, denom P lam ξ ≠ 0 := by
    intro ξ h0
    have := hlow ξ
    rw [h0, norm_zero] at this
    have hpos : 0 < c₁ * (1 + ‖ξ‖) ^ P.totalDegree := by positivity
    linarith
  have heq : resolventSymbol P lam = fun ξ => (denom P lam ξ)⁻¹ := by
    ext ξ; simp [resolventSymbol, denom]
  rw [heq]
  exact (denom_deriv_bounds P lam).1.inv hD_ne

private lemma norm_iteratedFDeriv_resolventSymbol_le {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : StronglyElliptic P) {lam : ℝ} (hlam : lam ≠ 0) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : Space n,
      ‖iteratedFDeriv ℝ r (resolventSymbol P lam) ξ‖ ≤
        C * ((1 + ‖ξ‖) ^ (P.totalDegree + r))⁻¹ := by
  obtain ⟨c₁, hc₁, hlow⟩ := norm_denom_lower hP hlam
  obtain ⟨hDsm, hDzero, hDup⟩ := denom_deriv_bounds P lam
  have hs_sm : ContDiff ℝ ∞ (resolventSymbol P lam) := resolventSymbol_contDiff hP hlam
  have hprod : ∀ ξ ∈ (univ : Set (Space n)), denom P lam ξ * resolventSymbol P lam ξ = 1 := by
    intro ξ _
    have hD_ne : denom P lam ξ ≠ 0 := by
      intro h0
      have := hlow ξ
      rw [h0, norm_zero] at this
      have hpos : 0 < c₁ * (1 + ‖ξ‖) ^ P.totalDegree := by positivity
      linarith
    simp only [resolventSymbol, denom, one_div]
    exact mul_inv_cancel₀ hD_ne
  obtain ⟨C, hC, hbd⟩ := iteratedFDeriv_inv_bound isOpen_univ
    (W := fun ξ : Space n => 1 + ‖ξ‖) (fun ξ _ => by positivity)
    hDsm.contDiffOn hs_sm.contDiffOn hprod hc₁ (fun ξ _ => hlow ξ)
    (fun k hk ξ _ => hDzero k hk ξ)
    (fun k hk => by
      obtain ⟨M, hM, hMbd⟩ := hDup k hk
      exact ⟨M, hM, fun ξ _ => hMbd ξ⟩) r
  exact ⟨C, hC, fun ξ => hbd ξ (mem_univ ξ)⟩

/-- Application 2: Smoothness and homogeneous derivative bounds on `{0}ᶜ` for
`Q_inv M w = ((-4 * π^2 * ‖w‖^2) ^ M)⁻¹`. -/
private def lapSymbol {n : ℕ} (M : ℕ) (w : Space n) : ℂ :=
  ((-4 * (π : ℂ) ^ 2) * ((‖w‖ ^ 2 : ℝ) : ℂ)) ^ M

private def lapSymbolInv {n : ℕ} (M : ℕ) (w : Space n) : ℂ :=
  (lapSymbol M w)⁻¹

private lemma lapSymbol_deriv_bounds {n : ℕ} (M : ℕ) :
    ContDiff ℝ ∞ (lapSymbol (n := n) M) ∧
    (∀ r : ℕ, 2 * M < r → ∀ w : Space n, iteratedFDeriv ℝ r (lapSymbol M) w = 0) ∧
    (∀ r : ℕ, r ≤ 2 * M → ∃ A : ℝ, 0 ≤ A ∧ ∀ w : Space n,
      ‖iteratedFDeriv ℝ r (lapSymbol M) w‖ ≤ A * ‖w‖ ^ (2 * M - r)) := by
  -- First prove for M = 1: lapSymbol 1 w = (-4 * π^2) * ∑ j, (w j : ℂ) * (w j : ℂ)
  have h1 : ContDiff ℝ ∞ (lapSymbol (n := n) 1) ∧
      (∀ r : ℕ, 2 < r → ∀ w : Space n, iteratedFDeriv ℝ r (lapSymbol 1) w = 0) ∧
      (∀ r : ℕ, r ≤ 2 → ∃ A : ℝ, 0 ≤ A ∧ ∀ w : Space n,
        ‖iteratedFDeriv ℝ r (lapSymbol 1) w‖ ≤ A * ‖w‖ ^ (2 - r)) := by
    have heq : lapSymbol (n := n) 1 =
        fun w => ∑ j : Fin n, (-4 * (π : ℂ) ^ 2) •
          (∏ _t : Fin 2, coordCLM j w) := by
      ext w
      dsimp only [lapSymbol]
      rw [pow_one, ← sum_sq_eq_norm_sq, Complex.ofReal_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp [Complex.ofReal_pow, Fin.prod_univ_two, coordCLM_apply, sq]
    have hterm : ∀ j : Fin n,
        ContDiff ℝ ∞ (fun w : Space n => (-4 * (π : ℂ) ^ 2) • ∏ _t : Fin 2, coordCLM j w) ∧
        (∀ r : ℕ, 2 < r → ∀ w : Space n,
          iteratedFDeriv ℝ r (fun w : Space n => (-4 * (π : ℂ) ^ 2) •
            ∏ _t : Fin 2, coordCLM j w) w = 0) ∧
        (∀ r : ℕ, r ≤ 2 → ∃ A : ℝ, 0 ≤ A ∧ ∀ w : Space n,
          ‖iteratedFDeriv ℝ r (fun w : Space n => (-4 * (π : ℂ) ^ 2) •
            ∏ _t : Fin 2, coordCLM j w) w‖ ≤ A * ‖w‖ ^ (2 - r)) := by
      intro j
      obtain ⟨hsm, hz, hbd⟩ := prod_clm_deriv_bounds 2 (fun _ => coordCLM j)
        (fun _ => norm_coordCLM_le_one j)
      refine ⟨hsm.const_smul _, ?_, ?_⟩
      · intro r hr w
        rw [iteratedFDeriv_const_smul_apply' (hsm.of_le (natCast_le_infty r)).contDiffAt,
          hz r hr w, smul_zero]
      · intro r hr
        obtain ⟨C, hC, hCbd⟩ := hbd r hr
        refine ⟨‖-4 * (π : ℂ) ^ 2‖ * C, by positivity, fun w => ?_⟩
        rw [iteratedFDeriv_const_smul_apply' (hsm.of_le (natCast_le_infty r)).contDiffAt,
          norm_smul, mul_assoc]
        gcongr; exact hCbd w
    rw [heq]
    refine ⟨ContDiff.sum fun j _ => (hterm j).1, ?_, ?_⟩
    · intro r hr w
      rw [iteratedFDeriv_fun_sum_apply fun j _ =>
        ((hterm j).1.of_le (natCast_le_infty r)).contDiffAt]
      exact Finset.sum_eq_zero fun j _ => (hterm j).2.1 r hr w
    · intro r hr
      choose A hA hAbd using fun j : Fin n => (hterm j).2.2 r hr
      refine ⟨∑ j : Fin n, A j, Finset.sum_nonneg fun j _ => hA j, fun w => ?_⟩
      rw [iteratedFDeriv_fun_sum_apply fun j _ =>
        ((hterm j).1.of_le (natCast_le_infty r)).contDiffAt, Finset.sum_mul]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => hAbd j w)
  -- Induct on M
  induction M with
  | zero =>
    have heq : lapSymbol (n := n) 0 = fun _ => (1 : ℂ) := by ext; simp [lapSymbol]
    rw [heq]
    refine ⟨contDiff_const, fun r hr w => ?_, fun r hr => ?_⟩
    · rw [iteratedFDeriv_const_of_ne (by omega), Pi.zero_apply]
    · have hr0 : r = 0 := by omega
      subst hr0
      exact ⟨1, zero_le_one, fun w => by simp⟩
  | succ M ih =>
    have hmul : lapSymbol (n := n) (M + 1) = fun w => lapSymbol M w * lapSymbol 1 w := by
      ext w; simp [lapSymbol, pow_succ]
    rw [hmul]
    refine ⟨ih.1.mul h1.1, ?_, ?_⟩
    · intro r hr w
      rw [← norm_eq_zero]
      have hle := norm_iteratedFDeriv_mul_le ih.1 h1.1 w (natCast_le_infty r)
      have h0 : (∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i (lapSymbol M) w‖ *
            ‖iteratedFDeriv ℝ (r - i) (lapSymbol 1) w‖) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : 2 * M < i
        · rw [ih.2.1 i hi w, norm_zero, mul_zero, zero_mul]
        · rw [h1.2.1 (r - i) (by omega) w, norm_zero, mul_zero]
      exact le_antisymm (hle.trans_eq h0) (norm_nonneg _)
    · intro r hr
      have hterm : ∀ i : Fin (r + 1), ∃ B : ℝ, 0 ≤ B ∧ ∀ w : Space n,
          (r.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 (lapSymbol M) w‖ *
            ‖iteratedFDeriv ℝ (r - i.1) (lapSymbol 1) w‖ ≤ B * ‖w‖ ^ (2 * (M + 1) - r) := by
        intro i
        by_cases hi : i.1 ≤ 2 * M ∧ r - i.1 ≤ 2
        · obtain ⟨A1, hA1, h1bd⟩ := ih.2.2 i.1 hi.1
          obtain ⟨A2, hA2, h2bd⟩ := h1.2.2 (r - i.1) hi.2
          refine ⟨(r.choose i.1 : ℝ) * A1 * A2, by positivity, fun w => ?_⟩
          have hexp : (2 * M - i.1) + (2 - (r - i.1)) = 2 * (M + 1) - r := by omega
          calc (r.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 (lapSymbol M) w‖ *
                ‖iteratedFDeriv ℝ (r - i.1) (lapSymbol 1) w‖
              ≤ (r.choose i.1 : ℝ) * (A1 * ‖w‖ ^ (2 * M - i.1)) *
                  (A2 * ‖w‖ ^ (2 - (r - i.1))) := by
                gcongr
                · exact h1bd w
                · exact h2bd w
            _ = (r.choose i.1 : ℝ) * A1 * A2 * (‖w‖ ^ (2 * M - i.1) * ‖w‖ ^ (2 - (r - i.1))) := by
                ring
            _ = (r.choose i.1 : ℝ) * A1 * A2 * ‖w‖ ^ (2 * (M + 1) - r) := by
                rw [← pow_add, hexp]
        · refine ⟨0, le_rfl, fun w => ?_⟩
          rcases not_and_or.mp hi with hgt1 | hgt2
          · rw [ih.2.1 i.1 (by omega) w, norm_zero, mul_zero, zero_mul, zero_mul]
          · rw [h1.2.1 (r - i.1) (by omega) w, norm_zero, mul_zero, zero_mul]
      choose B hB hBbd using hterm
      refine ⟨∑ i : Fin (r + 1), B i, Finset.sum_nonneg fun i _ => hB i, fun w => ?_⟩
      refine (norm_iteratedFDeriv_mul_le ih.1 h1.1 w (natCast_le_infty r)).trans ?_
      rw [sum_range_eq_sum_fin, Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ => hBbd i w

private lemma lapSymbol_ne_zero {n : ℕ} (M : ℕ) {w : Space n} (hw : w ≠ 0) :
    lapSymbol M w ≠ 0 := by
  dsimp only [lapSymbol]
  refine pow_ne_zero M (mul_ne_zero ?_ ?_)
  · refine mul_ne_zero (by norm_num) (pow_ne_zero 2 ?_)
    exact_mod_cast Real.pi_ne_zero
  · exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hw)

private lemma lapSymbolInv_contDiffOn {n : ℕ} (M : ℕ) :
    ContDiffOn ℝ ∞ (lapSymbolInv (n := n) M) ({0}ᶜ) :=
  (lapSymbol_deriv_bounds M).1.contDiffOn.inv fun _ hw => lapSymbol_ne_zero M hw

private lemma norm_iteratedFDeriv_lapSymbolInv_le {n : ℕ} (M r : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ w : Space n, w ≠ 0 →
      ‖iteratedFDeriv ℝ r (lapSymbolInv M) w‖ ≤ A * (‖w‖ ^ (2 * M + r))⁻¹ := by
  have hU : IsOpen ({(0 : Space n)}ᶜ) := isOpen_compl_singleton
  have hnorm : ∀ w : Space n, ‖lapSymbol M w‖ = (4 * π ^ 2) ^ M * ‖w‖ ^ (2 * M) := by
    intro w
    simp only [lapSymbol, norm_pow, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg Real.pi_pos.le]
    rw [mul_pow, ← pow_mul]
  obtain ⟨hsm, hzero, hup⟩ := lapSymbol_deriv_bounds (n := n) M
  obtain ⟨A, hA, hbd⟩ := iteratedFDeriv_inv_bound hU
    (W := fun w : Space n => ‖w‖) (fun w hw => norm_pos_iff.mpr hw)
    hsm.contDiffOn (lapSymbolInv_contDiffOn M)
    (fun w hw => mul_inv_cancel₀ (lapSymbol_ne_zero M hw))
    (c := (4 * π ^ 2) ^ M) (by positivity)
    (fun w _ => (hnorm w).ge)
    (fun k hk w _ => hzero k hk w)
    (fun k hk => by
      obtain ⟨B, hB, hBbd⟩ := hup k hk
      exact ⟨B, hB, fun w _ => hBbd w⟩) r
  exact ⟨A, hA, fun w hw => hbd w hw⟩

/-!
## Section 3: Smooth radial bump cutoff `χ_R` and uniform-in-`R` derivative bounds
-/

private def stdBump (n : ℕ) : ContDiffBump (0 : Space n) :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private def cutoff {n : ℕ} (R : ℝ) (ξ : Space n) : ℂ :=
  ((stdBump n (R⁻¹ • ξ) : ℝ) : ℂ)

private lemma cutoff_contDiff {n : ℕ} (R : ℝ) : ContDiff ℝ ∞ (cutoff (n := n) R) := by
  have h1 : ContDiff ℝ ∞ (fun ξ : Space n => stdBump n (R⁻¹ • ξ)) :=
    (stdBump n).contDiff.comp ((contDiff_const (c := R⁻¹)).smul contDiff_id)
  exact Complex.ofRealCLM.contDiff.comp h1

private lemma cutoff_eq_one {n : ℕ} {R : ℝ} (hR : 0 < R) {ξ : Space n} (hξ : ‖ξ‖ ≤ R) :
    cutoff R ξ = 1 := by
  dsimp only [cutoff]
  have hmem : R⁻¹ • ξ ∈ Metric.closedBall (0 : Space n) (stdBump n).rIn := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact (inv_mul_le_iff₀ hR).mpr (by simpa [stdBump] using hξ)
  rw [(stdBump n).one_of_mem_closedBall hmem, Complex.ofReal_one]

private lemma cutoff_eq_zero {n : ℕ} {R : ℝ} (hR : 0 < R) {ξ : Space n} (hξ : 2 * R ≤ ‖ξ‖) :
    cutoff R ξ = 0 := by
  dsimp only [cutoff]
  have hout : (stdBump n).rOut ≤ dist (R⁻¹ • ξ) 0 := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hR.le)]
    exact (le_inv_mul_iff₀ hR).mpr (by simpa [stdBump, mul_comm] using hξ)
  rw [(stdBump n).zero_of_le_dist hout, Complex.ofReal_zero]

private lemma norm_cutoff_le_one {n : ℕ} (R : ℝ) (ξ : Space n) : ‖cutoff R ξ‖ ≤ 1 := by
  dsimp only [cutoff]
  rw [Complex.norm_real, Real.norm_of_nonneg (stdBump n).nonneg]
  exact (stdBump n).le_one

private lemma norm_one_sub_cutoff_le_one {n : ℕ} (R : ℝ) (ξ : Space n) :
    ‖(1 : ℂ) - cutoff R ξ‖ ≤ 1 := by
  dsimp only [cutoff]
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_of_nonneg (sub_nonneg.mpr (stdBump n).le_one)]
  linarith [(stdBump n).nonneg (x := R⁻¹ • ξ)]

private lemma cutoff_hasCompactSupport {n : ℕ} {R : ℝ} (hR : 0 < R) :
    HasCompactSupport (cutoff (n := n) R) := by
  have h1 : HasCompactSupport (fun ξ : Space n => stdBump n (R⁻¹ • ξ)) :=
    (stdBump n).hasCompactSupport.comp_smul (inv_ne_zero hR.ne')
  exact h1.comp_left Complex.ofReal_zero

/-- Uniform-in-`R ≥ 1` derivative decay of `cutoff R` and `1 - cutoff R`:
`‖D^j (cutoff R) ξ‖ ≤ B_j * ((1 + ‖ξ‖) ^ j)⁻¹`. -/
private lemma norm_iteratedFDeriv_cutoff_le {n : ℕ} (j : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℝ, 1 ≤ R → ∀ ξ : Space n,
      ‖iteratedFDeriv ℝ j (cutoff R) ξ‖ ≤ B * ((1 + ‖ξ‖) ^ j)⁻¹ := by
  -- Bound `‖iteratedFDeriv ℝ j (stdBump n) η‖` on compact `tsupport`
  have hcont : Continuous (fun η : Space n => ‖iteratedFDeriv ℝ j (stdBump n) η‖) :=
    ((stdBump n).contDiff.continuous_iteratedFDeriv (natCast_le_infty j)).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Space n) 2).exists_bound_of_continuousOn
    hcont.continuousOn
  have hM_all : ∀ η : Space n, ‖iteratedFDeriv ℝ j (stdBump n) η‖ ≤ max M 0 := by
    intro η
    by_cases hη : η ∈ Metric.closedBall (0 : Space n) 2
    · exact (by simpa [Real.norm_of_nonneg (norm_nonneg _)] using hM η hη :
        ‖iteratedFDeriv ℝ j (stdBump n) η‖ ≤ M).trans (le_max_left _ _)
    · have hU : IsOpen (Metric.closedBall (0 : Space n) 2)ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl
      have hzero : EqOn (fun z : Space n => (stdBump n) z) (fun _ => (0 : ℝ))
          (Metric.closedBall (0 : Space n) 2)ᶜ := by
        intro z hz
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
        exact (stdBump n).zero_of_le_dist (by simpa [stdBump, dist_zero_right] using hz.le)
      rw [← iteratedFDerivWithin_of_isOpen j hU hη,
        iteratedFDerivWithin_congr hzero hη j,
        iteratedFDerivWithin_of_isOpen j hU hη,
        iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero]
      exact le_max_right _ _
  let B : ℝ := (3 : ℝ) ^ j * max M 0 + 1
  refine ⟨B, by positivity, fun R hR ξ => ?_⟩
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hnorm_eq : ‖iteratedFDeriv ℝ j (cutoff R) ξ‖ =
      (R⁻¹) ^ j * ‖iteratedFDeriv ℝ j (stdBump n) (R⁻¹ • ξ)‖ := by
    have hcomp : cutoff R = Complex.ofRealLI ∘ (fun z : Space n => stdBump n (R⁻¹ • z)) := rfl
    have hsc : ContDiff ℝ ∞ (fun z : Space n => stdBump n (R⁻¹ • z)) :=
      (stdBump n).contDiff.comp ((contDiff_const (c := R⁻¹)).smul contDiff_id)
    rw [hcomp, Complex.ofRealLI.norm_iteratedFDeriv_comp_left
      (hsc.of_le (natCast_le_infty j)).contDiffAt le_rfl,
      iteratedFDeriv_comp_const_smul R⁻¹ ((stdBump n).contDiff.of_le (natCast_le_infty j)),
      norm_smul, Real.norm_of_nonneg (by positivity)]
  rcases eq_or_ne j 0 with rfl | hj
  · simp only [pow_zero, inv_one, mul_one, norm_iteratedFDeriv_zero]
    exact (norm_cutoff_le_one R ξ).trans (by dsimp only [B]; linarith [le_max_right M 0])
  · rw [hnorm_eq]
    by_cases hξ : 2 * R < ‖ξ‖
    · have hout : R⁻¹ • ξ ∉ Metric.closedBall (0 : Space n) 2 := by
        rw [mem_closedBall_zero_iff, not_le, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
        exact (lt_inv_mul_iff₀ hRpos).mpr (by linarith)
      have hU : IsOpen (Metric.closedBall (0 : Space n) 2)ᶜ :=
        Metric.isClosed_closedBall.isOpen_compl
      have hzero : EqOn (fun z : Space n => (stdBump n) z) (fun _ => (0 : ℝ))
          (Metric.closedBall (0 : Space n) 2)ᶜ := by
        intro z hz
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hz
        exact (stdBump n).zero_of_le_dist (by simpa [stdBump, dist_zero_right] using hz.le)
      rw [← iteratedFDerivWithin_of_isOpen j hU hout,
        iteratedFDerivWithin_congr hzero hout j,
        iteratedFDerivWithin_of_isOpen j hU hout,
        iteratedFDeriv_zero_fun, Pi.zero_apply, norm_zero, mul_zero]
      positivity
    · push_neg at hξ
      have h13 : 1 + ‖ξ‖ ≤ 3 * R := by linarith
      have hRinv : (R⁻¹) ^ j ≤ (3 : ℝ) ^ j * ((1 + ‖ξ‖) ^ j)⁻¹ := by
        rw [inv_pow]
        calc (R ^ j)⁻¹ = (3 : ℝ) ^ j * ((3 * R) ^ j)⁻¹ := by
              rw [mul_pow, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
          _ ≤ (3 : ℝ) ^ j * ((1 + ‖ξ‖) ^ j)⁻¹ := by gcongr
      calc (R⁻¹) ^ j * ‖iteratedFDeriv ℝ j (stdBump n) (R⁻¹ • ξ)‖
          ≤ ((3 : ℝ) ^ j * ((1 + ‖ξ‖) ^ j)⁻¹) * max M 0 := by
            exact mul_le_mul hRinv (hM_all _) (norm_nonneg _) (by positivity)
        _ = ((3 : ℝ) ^ j * max M 0) * ((1 + ‖ξ‖) ^ j)⁻¹ := by ring
        _ ≤ B * ((1 + ‖ξ‖) ^ j)⁻¹ := by gcongr; dsimp only [B]; linarith

private lemma norm_iteratedFDeriv_one_sub_cutoff_le {n : ℕ} (j : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ R : ℝ, 1 ≤ R → ∀ ξ : Space n,
      ‖iteratedFDeriv ℝ j (fun η => (1 : ℂ) - cutoff R η) ξ‖ ≤ B * ((1 + ‖ξ‖) ^ j)⁻¹ := by
  obtain ⟨B, hB, hbd⟩ := norm_iteratedFDeriv_cutoff_le (n := n) j
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun R hR ξ => ?_⟩
  rcases eq_or_ne j 0 with rfl | hj
  · simp only [pow_zero, inv_one, mul_one, norm_iteratedFDeriv_zero]
    exact (norm_one_sub_cutoff_le_one R ξ).trans (le_max_right _ _)
  · have hsub : (fun η : Space n => (1 : ℂ) - cutoff R η) =
        fun η => (1 : ℂ) + -(cutoff R η) := by ext; ring
    have hneg_fn : (fun η : Space n => -(cutoff R η)) = -(cutoff R) := rfl
    rw [hsub, fun_iteratedFDeriv_add_apply (contDiff_const.of_le (natCast_le_infty j)).contDiffAt
      ((cutoff_contDiff R).neg.of_le (natCast_le_infty j)).contDiffAt,
      iteratedFDeriv_const_of_ne hj, Pi.zero_apply, zero_add, hneg_fn,
      iteratedFDeriv_neg_apply, norm_neg]
    exact (hbd R hR ξ).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

/-- Product of two smooth functions obeying order-`0` and order-`m` symbol bounds respectively. -/
private lemma norm_iteratedFDeriv_mul_decay {n m r : ℕ}
    {a b : Space n → ℂ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {A B : ℕ → ℝ} (hA : ∀ i ≤ r, 0 ≤ A i) (hB : ∀ i ≤ r, 0 ≤ B i)
    (ha_bd : ∀ i ≤ r, ∀ ξ : Space n, ‖iteratedFDeriv ℝ i a ξ‖ ≤ A i * ((1 + ‖ξ‖) ^ i)⁻¹)
    (hb_bd : ∀ i ≤ r, ∀ ξ : Space n, ‖iteratedFDeriv ℝ i b ξ‖ ≤ B i * ((1 + ‖ξ‖) ^ (m + i))⁻¹)
    (ξ : Space n) :
    ‖iteratedFDeriv ℝ r (fun η => a η * b η) ξ‖ ≤
      (∑ i ∈ Finset.range (r + 1), (r.choose i : ℝ) * A i * B (r - i)) *
        ((1 + ‖ξ‖) ^ (m + r))⁻¹ := by
  refine (norm_iteratedFDeriv_mul_le ha hb ξ (natCast_le_infty r)).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hir : i ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hri : r - i ≤ r := Nat.sub_le r i
  have h1 := ha_bd i hir ξ
  have h2 := hb_bd (r - i) hri ξ
  have hexp : i + (m + (r - i)) = m + r := by omega
  have hpow : ((1 + ‖ξ‖) ^ i)⁻¹ * ((1 + ‖ξ‖) ^ (m + (r - i)))⁻¹ = ((1 + ‖ξ‖) ^ (m + r))⁻¹ := by
    rw [← mul_inv, ← pow_add, hexp]
  calc (r.choose i : ℝ) * ‖iteratedFDeriv ℝ i a ξ‖ * ‖iteratedFDeriv ℝ (r - i) b ξ‖
      ≤ (r.choose i : ℝ) * (A i * ((1 + ‖ξ‖) ^ i)⁻¹) *
          (B (r - i) * ((1 + ‖ξ‖) ^ (m + (r - i)))⁻¹) := by
        have := hA i hir; have := hB (r - i) hri
        gcongr
    _ = (r.choose i : ℝ) * A i * B (r - i) *
          (((1 + ‖ξ‖) ^ i)⁻¹ * ((1 + ‖ξ‖) ^ (m + (r - i)))⁻¹) := by ring
    _ = (r.choose i : ℝ) * A i * B (r - i) * ((1 + ‖ξ‖) ^ (m + r))⁻¹ := by rw [hpow]

/-!
## Section 4: Coordinate derivatives, Laplacian, and Fourier transform identity
-/

private def coordDeriv {n : ℕ} (j : Fin n) (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  fderiv ℝ f ξ (basisVec j)

private def laplacian {n : ℕ} (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∑ j : Fin n, coordDeriv j (coordDeriv j f) ξ

private def iterLaplacian {n : ℕ} : ℕ → (Space n → ℂ) → (Space n → ℂ)
  | 0, f => f
  | N + 1, f => laplacian (iterLaplacian N f)

private lemma contDiff_coordDeriv {n : ℕ} (j : Fin n) {f : Space n → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (coordDeriv j f) := by
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  exact (ContinuousLinearMap.apply ℝ ℂ (basisVec j)).contDiff.comp hfd

private lemma contDiff_laplacian {n : ℕ} {f : Space n → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (laplacian f) :=
  ContDiff.sum fun j _ => contDiff_coordDeriv j (contDiff_coordDeriv j hf)

private lemma contDiff_iterLaplacian {n : ℕ} (N : ℕ) {f : Space n → ℂ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (iterLaplacian N f) := by
  induction N with
  | zero => exact hf
  | succ N ih => exact contDiff_laplacian ih

private lemma norm_iteratedFDeriv_coordDeriv_le {n : ℕ} (j : Fin n) {f : Space n → ℂ}
    (hf : ContDiff ℝ ∞ f) (r : ℕ) (ξ : Space n) :
    ‖iteratedFDeriv ℝ r (coordDeriv j f) ξ‖ ≤ ‖iteratedFDeriv ℝ (r + 1) f ξ‖ := by
  let ev : (Space n →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (basisVec j)
  have hev : ‖ev‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => ?_
    rw [one_mul]
    calc ‖T (basisVec j)‖ ≤ ‖T‖ * ‖basisVec j‖ := T.le_opNorm _
      _ = ‖T‖ := by rw [norm_basisVec, mul_one]
  have hcomp : coordDeriv j f = ev ∘ fderiv ℝ f := rfl
  have hfd : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  rw [hcomp, ev.iteratedFDeriv_comp_left (hfd.of_le (natCast_le_infty r)).contDiffAt le_rfl]
  calc ‖ev.compContinuousMultilinearMap (iteratedFDeriv ℝ r (fderiv ℝ f) ξ)‖
      ≤ ‖ev‖ * ‖iteratedFDeriv ℝ r (fderiv ℝ f) ξ‖ := ev.norm_compContinuousMultilinearMap_le _
    _ ≤ 1 * ‖iteratedFDeriv ℝ r (fderiv ℝ f) ξ‖ := mul_le_mul_of_nonneg_right hev (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ (r + 1) f ξ‖ := by rw [one_mul, norm_iteratedFDeriv_fderiv]

private lemma norm_iteratedFDeriv_laplacian_le {n : ℕ} {f : Space n → ℂ}
    (hf : ContDiff ℝ ∞ f) (r : ℕ) (ξ : Space n) :
    ‖iteratedFDeriv ℝ r (laplacian f) ξ‖ ≤ (n : ℝ) * ‖iteratedFDeriv ℝ (r + 2) f ξ‖ := by
  have hsm : ∀ j : Fin n, ContDiff ℝ ∞ (coordDeriv j (coordDeriv j f)) :=
    fun j => contDiff_coordDeriv j (contDiff_coordDeriv j hf)
  have hsum : iteratedFDeriv ℝ r (laplacian f) ξ =
      ∑ j : Fin n, iteratedFDeriv ℝ r (coordDeriv j (coordDeriv j f)) ξ :=
    iteratedFDeriv_fun_sum_apply fun j _ => ((hsm j).of_le (natCast_le_infty r)).contDiffAt
  rw [hsum]
  calc ‖∑ j : Fin n, iteratedFDeriv ℝ r (coordDeriv j (coordDeriv j f)) ξ‖
      ≤ ∑ j : Fin n, ‖iteratedFDeriv ℝ r (coordDeriv j (coordDeriv j f)) ξ‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin n, ‖iteratedFDeriv ℝ (r + 2) f ξ‖ := by
        refine Finset.sum_le_sum fun j _ => ?_
        exact (norm_iteratedFDeriv_coordDeriv_le j (contDiff_coordDeriv j hf) r ξ).trans
          (norm_iteratedFDeriv_coordDeriv_le j hf (r + 1) ξ)
    _ = (n : ℝ) * ‖iteratedFDeriv ℝ (r + 2) f ξ‖ := by
        simp [Finset.sum_const, nsmul_eq_mul]

private lemma norm_iteratedFDeriv_iterLaplacian_le {n : ℕ} (N : ℕ) {f : Space n → ℂ}
    (hf : ContDiff ℝ ∞ f) (r : ℕ) (ξ : Space n) :
    ‖iteratedFDeriv ℝ r (iterLaplacian N f) ξ‖ ≤
      (n : ℝ) ^ N * ‖iteratedFDeriv ℝ (r + 2 * N) f ξ‖ := by
  induction N generalizing r with
  | zero => simp [iterLaplacian]
  | succ N ih =>
    calc ‖iteratedFDeriv ℝ r (laplacian (iterLaplacian N f)) ξ‖
        ≤ (n : ℝ) * ‖iteratedFDeriv ℝ (r + 2) (iterLaplacian N f) ξ‖ :=
          norm_iteratedFDeriv_laplacian_le (contDiff_iterLaplacian N hf) r ξ
      _ ≤ (n : ℝ) * ((n : ℝ) ^ N * ‖iteratedFDeriv ℝ ((r + 2) + 2 * N) f ξ‖) := by
          gcongr; exact ih (r + 2)
      _ = (n : ℝ) ^ (N + 1) * ‖iteratedFDeriv ℝ (r + 2 * (N + 1)) f ξ‖ := by
          have hexp : r + 2 + 2 * N = r + 2 * (N + 1) := by omega
          rw [hexp, pow_succ]; ring

private lemma coordDeriv_add {n : ℕ} (j : Fin n) {f g : Space n → ℂ}
    (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) :
    coordDeriv j (fun ξ => f ξ + g ξ) = fun ξ => coordDeriv j f ξ + coordDeriv j g ξ := by
  ext ξ
  simp [coordDeriv, fderiv_fun_add (hf ξ) (hg ξ)]

private lemma laplacian_add {n : ℕ} {f g : Space n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    laplacian (fun ξ => f ξ + g ξ) = fun ξ => laplacian f ξ + laplacian g ξ := by
  ext ξ
  simp only [laplacian]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hf1 : Differentiable ℝ f := hf.differentiable (by simp)
  have hg1 : Differentiable ℝ g := hg.differentiable (by simp)
  have hf2 : Differentiable ℝ (coordDeriv j f) := (contDiff_coordDeriv j hf).differentiable (by simp)
  have hg2 : Differentiable ℝ (coordDeriv j g) := (contDiff_coordDeriv j hg).differentiable (by simp)
  rw [coordDeriv_add j hf1 hg1, coordDeriv_add j hf2 hg2]

private lemma iterLaplacian_add {n : ℕ} (N : ℕ) {f g : Space n → ℂ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    iterLaplacian N (fun ξ => f ξ + g ξ) = fun ξ => iterLaplacian N f ξ + iterLaplacian N g ξ := by
  induction N with
  | zero => rfl
  | succ N ih =>
    simp only [iterLaplacian, ih]
    exact laplacian_add (contDiff_iterLaplacian N hf) (contDiff_iterLaplacian N hg)

private lemma coordDeriv_eq_of_eventuallyEq {n : ℕ} (j : Fin n) {f g : Space n → ℂ} {ξ : Space n}
    (h : f =ᶠ[𝓝 ξ] g) : coordDeriv j f ξ = coordDeriv j g ξ := by
  simp [coordDeriv, h.fderiv_eq]

private lemma iterLaplacian_eq_of_eqOn_open {n : ℕ} (N : ℕ) {U : Set (Space n)} (hU : IsOpen U)
    {f g : Space n → ℂ} (hfg : EqOn f g U) :
    EqOn (iterLaplacian N f) (iterLaplacian N g) U := by
  induction N with
  | zero => exact hfg
  | succ N ih =>
    intro ξ hξ
    have hev : iterLaplacian N f =ᶠ[𝓝 ξ] iterLaplacian N g :=
      Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hξ, ih⟩
    have hcd : ∀ j : Fin n,
        coordDeriv j (iterLaplacian N f) =ᶠ[𝓝 ξ] coordDeriv j (iterLaplacian N g) := by
      intro j
      refine Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hξ, fun η hη => ?_⟩
      exact coordDeriv_eq_of_eventuallyEq j
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨U, hU.mem_nhds hη, ih⟩)
    simp only [iterLaplacian, laplacian]
    refine Finset.sum_congr rfl fun j _ => coordDeriv_eq_of_eventuallyEq j (hcd j)

private lemma iterLaplacian_zero {n : ℕ} (N : ℕ) :
    iterLaplacian (n := n) N (fun _ => (0 : ℂ)) = fun _ => 0 := by
  induction N with
  | zero => rfl
  | succ N ih =>
    ext ξ
    have hcd : ∀ j : Fin n, coordDeriv j (fun _ : Space n => (0 : ℂ)) = fun _ => 0 := by
      intro j; ext η; simp [coordDeriv, fderiv_const_apply]
    simp [iterLaplacian, ih, laplacian, hcd, coordDeriv, fderiv_const_apply]

private lemma integrable_fourier_integrand {n : ℕ} {f : Space n → ℂ}
    (hf : Integrable f volume) (w : Space n) :
    Integrable (fun ξ : Space n => 𝐞 (-⟪ξ, w⟫_ℝ) • f ξ) volume :=
  hf.norm.mono'
    (((Real.continuous_fourierChar.comp
      ((continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)).aestronglyMeasurable).smul
      hf.aestronglyMeasurable)
    (Eventually.of_forall fun ξ => by rw [Circle.norm_smul])

private lemma fourier_add {n : ℕ} {f g : Space n → ℂ}
    (hf : Integrable f volume) (hg : Integrable g volume) (w : Space n) :
    𝓕 (fun ξ => f ξ + g ξ) w = 𝓕 f w + 𝓕 g w := by
  simp only [Real.fourier_eq, smul_add]
  exact integral_add (integrable_fourier_integrand hf w) (integrable_fourier_integrand hg w)

private lemma fourier_coordDeriv {n : ℕ} (j : Fin n) {f : Space n → ℂ}
    (hf : Integrable f volume) (hd : Differentiable ℝ f) (hf' : Integrable (fderiv ℝ f) volume)
    (w : Space n) :
    𝓕 (coordDeriv j f) w = (2 * (π : ℂ) * Complex.I * (w j : ℂ)) * 𝓕 f w := by
  have h1 := Real.fourier_continuousLinearMap_apply (a := basisVec j) (v := w) hf'
  have h2 := congrArg (fun T : Space n → (Space n →L[ℝ] ℂ) => T w (basisVec j))
    (Real.fourier_fderiv hf hd hf')
  have hcd_eq : coordDeriv j f = fun x => (fderiv ℝ f x) (basisVec j) := rfl
  rw [hcd_eq, ← h1, h2]
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply, innerSL_apply_apply ℝ,
    inner_basisVec_right, neg_smul, smul_neg, neg_neg, Complex.real_smul, smul_eq_mul]
  ring

private lemma fourier_laplacian {n : ℕ} {f : Space n → ℂ} (hf : ContDiff ℝ ∞ f)
    (h0 : Integrable f volume)
    (h1 : Integrable (iteratedFDeriv ℝ 1 f) volume)
    (h2 : Integrable (iteratedFDeriv ℝ 2 f) volume) (w : Space n) :
    𝓕 (laplacian f) w = lapSymbol 1 w * 𝓕 f w := by
  have hfd1 : Integrable (fderiv ℝ f) volume := by
    have hmeas : AEStronglyMeasurable (fderiv ℝ f) volume :=
      (hf.continuous_fderiv (by simp)).aestronglyMeasurable
    refine h1.norm.mono' hmeas (Eventually.of_forall fun ξ => ?_)
    rw [norm_iteratedFDeriv_one]
  have hcd_int : ∀ j : Fin n, Integrable (coordDeriv j f) volume := by
    intro j
    have hmeas : AEStronglyMeasurable (coordDeriv j f) volume :=
      (contDiff_coordDeriv j hf).continuous.aestronglyMeasurable
    refine h1.norm.mono' hmeas (Eventually.of_forall fun ξ => ?_)
    have := norm_iteratedFDeriv_coordDeriv_le j hf 0 ξ
    simpa [norm_iteratedFDeriv_zero] using this
  have hcd_fd_int : ∀ j : Fin n, Integrable (fderiv ℝ (coordDeriv j f)) volume := by
    intro j
    have hmeas : AEStronglyMeasurable (fderiv ℝ (coordDeriv j f)) volume :=
      ((contDiff_coordDeriv j hf).continuous_fderiv (by simp)).aestronglyMeasurable
    refine h2.norm.mono' hmeas (Eventually.of_forall fun ξ => ?_)
    have := norm_iteratedFDeriv_coordDeriv_le j hf 1 ξ
    simpa [norm_iteratedFDeriv_fderiv] using this
  have hcd2_int : ∀ j : Fin n, Integrable (coordDeriv j (coordDeriv j f)) volume := by
    intro j
    have hmeas : AEStronglyMeasurable (coordDeriv j (coordDeriv j f)) volume :=
      (contDiff_coordDeriv j (contDiff_coordDeriv j hf)).continuous.aestronglyMeasurable
    refine h2.norm.mono' hmeas (Eventually.of_forall fun ξ => ?_)
    have := norm_iteratedFDeriv_coordDeriv_le j (contDiff_coordDeriv j hf) 0 ξ
    have h2' := norm_iteratedFDeriv_coordDeriv_le j hf 1 ξ
    simpa [norm_iteratedFDeriv_zero] using this.trans h2'
  have hsum_f : 𝓕 (laplacian f) w = ∑ j : Fin n, 𝓕 (coordDeriv j (coordDeriv j f)) w := by
    simp only [Real.fourier_eq, laplacian, Finset.smul_sum]
    exact integral_finsetSum _ fun j _ => integrable_fourier_integrand (hcd2_int j) w
  rw [hsum_f]
  have hterm : ∀ j : Fin n, 𝓕 (coordDeriv j (coordDeriv j f)) w =
      (-4 * (π : ℂ) ^ 2) * ((w j : ℂ) ^ 2) * 𝓕 f w := by
    intro j
    rw [fourier_coordDeriv j (hcd_int j) ((contDiff_coordDeriv j hf).differentiable (by simp))
      (hcd_fd_int j) w,
      fourier_coordDeriv j h0 (hf.differentiable (by simp)) hfd1 w]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    calc (2 * (π : ℂ) * Complex.I * (w j : ℂ)) *
          ((2 * (π : ℂ) * Complex.I * (w j : ℂ)) * 𝓕 f w)
        = (4 * (π : ℂ) ^ 2 * Complex.I ^ 2) * ((w j : ℂ) ^ 2) * 𝓕 f w := by ring
      _ = (-4 * (π : ℂ) ^ 2) * ((w j : ℂ) ^ 2) * 𝓕 f w := by rw [hI]; ring
  simp_rw [hterm, ← Finset.sum_mul, ← Finset.mul_sum, lapSymbol, pow_one,
    ← sum_sq_eq_norm_sq, Complex.ofReal_sum, Complex.ofReal_pow]

private lemma fourier_iterLaplacian {n : ℕ} (N : ℕ) {f : Space n → ℂ} (hf : ContDiff ℝ ∞ f)
    (hint : ∀ r ≤ 2 * N, Integrable (iteratedFDeriv ℝ r f) volume) (w : Space n) :
    𝓕 (iterLaplacian N f) w = lapSymbol N w * 𝓕 f w := by
  induction N with
  | zero => simp [iterLaplacian, lapSymbol]
  | succ N ih =>
    have h_int_N : ∀ j ≤ 2, Integrable (iteratedFDeriv ℝ j (iterLaplacian N f)) volume := by
      intro j hj
      have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ j (iterLaplacian N f)) volume :=
        ((contDiff_iterLaplacian N hf).continuous_iteratedFDeriv
          (natCast_le_infty j)).aestronglyMeasurable
      refine ((hint (j + 2 * N) (by omega)).norm.const_mul ((n : ℝ) ^ N)).mono' hmeas
        (Eventually.of_forall fun ξ => ?_)
      exact norm_iteratedFDeriv_iterLaplacian_le N hf j ξ
    have h0_N : Integrable (iterLaplacian N f) volume := by
      refine (h_int_N 0 (by omega)).norm.mono'
        (contDiff_iterLaplacian N hf).continuous.aestronglyMeasurable
        (Eventually.of_forall fun ξ => by simp [norm_iteratedFDeriv_zero])
    simp only [iterLaplacian]
    rw [fourier_laplacian (contDiff_iterLaplacian N hf) h0_N
      (h_int_N 1 (by omega)) (h_int_N 2 le_rfl) w,
      ih (fun r hr => hint r (by omega))]
    simp only [lapSymbol, pow_succ, pow_one]
    ring

/-- Integrability of `‖ξ‖^p * ‖iteratedFDeriv ℝ q (iterLaplacian M f) ξ‖` whenever
`‖D^r f ξ‖ ≤ C * ((1 + ‖ξ‖)^(m + r))⁻¹` and `n + p < m + 2 * M + q`. -/
private lemma integrable_pow_mul_iteratedFDeriv_iterLaplacian {n m M p q : ℕ}
    {f : Space n → ℂ} (hf : ContDiff ℝ ∞ f)
    (hbd : ∃ C : ℝ, ∀ ξ : Space n,
      ‖iteratedFDeriv ℝ (q + 2 * M) f ξ‖ ≤ C * ((1 + ‖ξ‖) ^ (m + (q + 2 * M)))⁻¹)
    (hdeg : n + p < m + (q + 2 * M)) :
    Integrable (fun ξ : Space n => ‖ξ‖ ^ p * ‖iteratedFDeriv ℝ q (iterLaplacian M f) ξ‖) volume := by
  obtain ⟨C, hCbd⟩ := hbd
  have hmeas : AEStronglyMeasurable
      (fun ξ : Space n => ‖ξ‖ ^ p * ‖iteratedFDeriv ℝ q (iterLaplacian M f) ξ‖) volume :=
    ((continuous_norm.pow p).mul
      (((contDiff_iterLaplacian M hf).continuous_iteratedFDeriv
        (natCast_le_infty q)).norm)).aestronglyMeasurable
  have hr_gt : n < m + (q + 2 * M) - p := by omega
  have hint := integrable_one_add_norm_pow (n := n) hr_gt
  refine (hint.const_mul ((n : ℝ) ^ M * max C 0)).mono' hmeas (Eventually.of_forall fun ξ => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have h1 : ‖iteratedFDeriv ℝ q (iterLaplacian M f) ξ‖ ≤
      (n : ℝ) ^ M * (max C 0 * ((1 + ‖ξ‖) ^ (m + (q + 2 * M)))⁻¹) := by
    refine (norm_iteratedFDeriv_iterLaplacian_le M hf q ξ).trans ?_
    gcongr
    exact (hCbd ξ).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  have hexp : p + (m + (q + 2 * M) - p) = m + (q + 2 * M) := by omega
  have hξp : ‖ξ‖ ^ p ≤ (1 + ‖ξ‖) ^ p := by gcongr; linarith
  calc ‖ξ‖ ^ p * ‖iteratedFDeriv ℝ q (iterLaplacian M f) ξ‖
      ≤ (1 + ‖ξ‖) ^ p * ((n : ℝ) ^ M * (max C 0 * ((1 + ‖ξ‖) ^ (m + (q + 2 * M)))⁻¹)) :=
        mul_le_mul hξp h1 (norm_nonneg _) (by positivity)
    _ = (n : ℝ) ^ M * max C 0 *
          ((1 + ‖ξ‖) ^ p * ((1 + ‖ξ‖) ^ (m + (q + 2 * M)))⁻¹) := by ring
    _ = (n : ℝ) ^ M * max C 0 * ((1 + ‖ξ‖) ^ (m + (q + 2 * M) - p))⁻¹ := by
        congr 1
        conv_lhs => rw [← hexp]
        rw [pow_add, mul_inv, ← mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero p (by positivity)), one_mul]

/-!
## Section 5: Construction of `K₀` and `K`, smoothness, rapid decay, and global `ContDiff`
-/

private def kernelCore {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (lam : ℝ) (w : Space n) : ℂ :=
  if w = 0 then
    if n < P.totalDegree then 𝓕 (resolventSymbol P lam) 0 else 0
  else
    lapSymbolInv (n + 1) w * 𝓕 (iterLaplacian (n + 1) (resolventSymbol P lam)) w

private def kernel {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (lam : ℝ) (x : Space n) : ℂ :=
  kernelCore P lam ((-(1 / (2 * π)) : ℝ) • x)

private lemma kernelCore_eq_of_ge {n : ℕ} {P : MvPolynomial (Fin n) ℝ} (hP : StronglyElliptic P)
    {lam : ℝ} (hlam : lam ≠ 0) {M : ℕ} (hM : n + 1 ≤ M) {w : Space n} (hw : w ≠ 0) :
    kernelCore P lam w =
      lapSymbolInv M w * 𝓕 (iterLaplacian M (resolventSymbol P lam)) w := by
  let s := resolventSymbol P lam
  have hs_sm : ContDiff ℝ ∞ s := resolventSymbol_contDiff hP hlam
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hM
  have hiter_add_all : ∀ j : ℕ, iterLaplacian (n + 1 + j) s = iterLaplacian j (iterLaplacian (n + 1) s) := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      show iterLaplacian ((n + 1 + j) + 1) s = laplacian (iterLaplacian j (iterLaplacian (n + 1) s))
      simp only [iterLaplacian, ih]
  have hiter_add : iterLaplacian (n + 1 + d) s = iterLaplacian d (iterLaplacian (n + 1) s) :=
    hiter_add_all d
  have hint_d : ∀ r ≤ 2 * d, Integrable (iteratedFDeriv ℝ r (iterLaplacian (n + 1) s)) volume := by
    intro r _
    obtain ⟨C, _, hCbd⟩ := norm_iteratedFDeriv_resolventSymbol_le hP hlam (r + 2 * (n + 1))
    have h1 := integrable_pow_mul_iteratedFDeriv_iterLaplacian (n := n) (m := P.totalDegree)
      (M := n + 1) (p := 0) (q := r) hs_sm ⟨C, hCbd⟩ (by omega)
    have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ r (iterLaplacian (n + 1) s)) volume :=
      ((contDiff_iterLaplacian (n + 1) hs_sm).continuous_iteratedFDeriv
        (natCast_le_infty r)).aestronglyMeasurable
    refine h1.mono' hmeas (Eventually.of_forall fun ξ => ?_)
    simp only [pow_zero, one_mul, le_refl]
  simp only [kernelCore, if_neg hw]
  change lapSymbolInv (n + 1) w * 𝓕 (iterLaplacian (n + 1) s) w =
    lapSymbolInv (n + 1 + d) w * 𝓕 (iterLaplacian (n + 1 + d) s) w
  rw [hiter_add, fourier_iterLaplacian d (contDiff_iterLaplacian (n + 1) hs_sm) hint_d w]
  have hne : lapSymbol d w ≠ 0 := lapSymbol_ne_zero d hw
  have hmul : lapSymbolInv (n + 1 + d) w * lapSymbol d w = lapSymbolInv (n + 1) w := by
    simp only [lapSymbolInv, lapSymbol, pow_add, mul_inv]
    rw [mul_assoc, inv_mul_cancel₀ (by simpa [lapSymbol] using hne), mul_one]
  rw [← mul_assoc, hmul]

private lemma kernelCore_contDiffOn {n : ℕ} {P : MvPolynomial (Fin n) ℝ} (hP : StronglyElliptic P)
    {lam : ℝ} (hlam : lam ≠ 0) :
    ContDiffOn ℝ ∞ (kernelCore P lam) ({0}ᶜ) := by
  rw [contDiffOn_infty]
  intro k
  let M : ℕ := n + k + 1
  have hM : n + 1 ≤ M := by omega
  let s := resolventSymbol P lam
  have hs_sm : ContDiff ℝ ∞ s := resolventSymbol_contDiff hP hlam
  have hfour_sm : ContDiff ℝ k (𝓕 (iterLaplacian M s)) := by
    refine Real.contDiff_fourier (N := (k : ℕ∞)) fun j hj => ?_
    have hjk : j ≤ k := by exact_mod_cast hj
    obtain ⟨C, _, hCbd⟩ := norm_iteratedFDeriv_resolventSymbol_le hP hlam (0 + 2 * M)
    have h1 := integrable_pow_mul_iteratedFDeriv_iterLaplacian (n := n) (m := P.totalDegree)
      (M := M) (p := j) (q := 0) hs_sm ⟨C, hCbd⟩ (by omega)
    simpa [norm_iteratedFDeriv_zero] using h1
  have hprod_sm : ContDiffOn ℝ k
      (fun w => lapSymbolInv M w * 𝓕 (iterLaplacian M s) w) ({0}ᶜ) :=
    ((lapSymbolInv_contDiffOn M).of_le (natCast_le_infty k)).mul hfour_sm.contDiffOn
  exact hprod_sm.congr fun w hw => kernelCore_eq_of_ge hP hlam hM hw

private lemma kernelCore_rapid_decay {n : ℕ} {P : MvPolynomial (Fin n) ℝ} (hP : StronglyElliptic P)
    {lam : ℝ} (hlam : lam ≠ 0) (k N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Space n, (1 / (2 * π) : ℝ) ≤ ‖w‖ →
      ‖iteratedFDeriv ℝ k (kernelCore P lam) w‖ ≤ C / ‖w‖ ^ N := by
  let M : ℕ := n + k + 1
  have hM : n + 1 ≤ M := by omega
  let s := resolventSymbol P lam
  have hs_sm : ContDiff ℝ ∞ s := resolventSymbol_contDiff hP hlam
  let f : Space n → ℂ := iterLaplacian M s
  have hf_sm : ContDiff ℝ (N : ℕ∞) f :=
    (contDiff_iterLaplacian M hs_sm).of_le (natCast_le_infty N)
  have hf_int : ∀ (p q : ℕ), (p : ℕ∞) ≤ (k : ℕ∞) → (q : ℕ∞) ≤ (N : ℕ∞) →
      Integrable (fun v : Space n => ‖v‖ ^ p * ‖iteratedFDeriv ℝ q f v‖) volume := by
    intro p q hp _
    have hpk : p ≤ k := by exact_mod_cast hp
    obtain ⟨C, _, hCbd⟩ := norm_iteratedFDeriv_resolventSymbol_le hP hlam (q + 2 * M)
    exact integrable_pow_mul_iteratedFDeriv_iterLaplacian (n := n) (m := P.totalDegree)
      (M := M) (p := p) (q := q) hs_sm ⟨C, hCbd⟩ (by omega)
  have hfour_sm : ContDiff ℝ k (𝓕 f) :=
    Real.contDiff_fourier (N := (k : ℕ∞)) fun p hp => by
      simpa [norm_iteratedFDeriv_zero] using hf_int p 0 hp bot_le
  -- Bound on `‖w‖ ^ N * ‖iteratedFDeriv ℝ j (𝓕 f) w‖` for all `j ≤ k`
  let B_four : ℕ → ℝ := fun j =>
    (2 * π) ^ j * (2 * j + 2) ^ N *
      ∑ p ∈ Finset.range (j + 1) ×ˢ Finset.range (N + 1),
        ∫ v : Space n, ‖v‖ ^ p.1 * ‖iteratedFDeriv ℝ p.2 f v‖ ∂volume
  have hB_four : ∀ j ≤ k, ∀ w : Space n,
      ‖w‖ ^ N * ‖iteratedFDeriv ℝ j (𝓕 f) w‖ ≤ B_four j := by
    intro j hj w
    exact Real.pow_mul_norm_iteratedFDeriv_fourier_le hf_sm hf_int
      (by exact_mod_cast hj) le_rfl w
  choose A hA hAbd using fun i : Fin (k + 1) => norm_iteratedFDeriv_lapSymbolInv_le (n := n) M i.1
  let r0 : ℝ := 1 / (2 * π)
  have hr0 : 0 < r0 := by positivity
  let C : ℝ := (∑ i : Fin (k + 1),
      (k.choose i.1 : ℝ) * (A i * (r0 ^ (2 * M + i.1))⁻¹) * max (B_four (k - i.1)) 0) + 1
  have hC : 0 < C := by
    have hnn : 0 ≤ ∑ i : Fin (k + 1),
        (k.choose i.1 : ℝ) * (A i * (r0 ^ (2 * M + i.1))⁻¹) * max (B_four (k - i.1)) 0 :=
      Finset.sum_nonneg fun i _ => by have := hA i; positivity
    linarith
  refine ⟨C, hC, fun w hw => ?_⟩
  have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr0 hw)
  have hU : IsOpen ({(0 : Space n)}ᶜ) := isOpen_compl_singleton
  have heq_open : EqOn (kernelCore P lam) (fun y => lapSymbolInv M y * 𝓕 f y) ({0}ᶜ) :=
    fun y hy => kernelCore_eq_of_ge hP hlam hM hy
  rw [← iteratedFDerivWithin_of_isOpen k hU hw0,
    iteratedFDerivWithin_congr heq_open hw0 k]
  refine (norm_iteratedFDerivWithin_mul_le
    ((lapSymbolInv_contDiffOn M).of_le (natCast_le_infty k))
    hfour_sm.contDiffOn hU.uniqueDiffOn hw0 le_rfl).trans ?_
  rw [sum_range_eq_sum_fin, le_div_iff₀ (pow_pos (lt_of_lt_of_le hr0 hw) N)]
  rw [Finset.sum_mul]
  calc ∑ i : Fin (k + 1),
        (k.choose i.1 : ℝ) * ‖iteratedFDerivWithin ℝ i.1 (lapSymbolInv M) ({0}ᶜ) w‖ *
          ‖iteratedFDerivWithin ℝ (k - i.1) (𝓕 f) ({0}ᶜ) w‖ * ‖w‖ ^ N
      = ∑ i : Fin (k + 1),
        (k.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 (lapSymbolInv M) w‖ *
          (‖w‖ ^ N * ‖iteratedFDeriv ℝ (k - i.1) (𝓕 f) w‖) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [iteratedFDerivWithin_of_isOpen i.1 hU hw0,
          iteratedFDerivWithin_of_isOpen (k - i.1) hU hw0]
        ring
    _ ≤ ∑ i : Fin (k + 1),
        (k.choose i.1 : ℝ) * (A i * (r0 ^ (2 * M + i.1))⁻¹) * max (B_four (k - i.1)) 0 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h1 : ‖iteratedFDeriv ℝ i.1 (lapSymbolInv M) w‖ ≤ A i * (r0 ^ (2 * M + i.1))⁻¹ :=
          (hAbd i w hw0).trans (mul_le_mul_of_nonneg_left
            (inv_anti₀ (pow_pos hr0 _) (pow_le_pow_left₀ hr0.le hw _)) (hA i).le)
        have h2 : ‖w‖ ^ N * ‖iteratedFDeriv ℝ (k - i.1) (𝓕 f) w‖ ≤ max (B_four (k - i.1)) 0 :=
          (hB_four (k - i.1) (Nat.sub_le k i.1) w).trans (le_max_left _ _)
        have hA' := hA i
        gcongr
    _ ≤ C := by dsimp only [C]; linarith

private lemma kernelCore_contDiff_of_lt {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : StronglyElliptic P) {lam : ℝ} (hlam : lam ≠ 0) {k : ℕ} (hk : n + k < P.totalDegree) :
    ContDiff ℝ k (kernelCore P lam) := by
  let s := resolventSymbol P lam
  have hs_sm : ContDiff ℝ ∞ s := resolventSymbol_contDiff hP hlam
  have hnm : n < P.totalDegree := by omega
  -- Show `kernelCore P lam = 𝓕 s` everywhere
  have heq : kernelCore P lam = 𝓕 s := by
    ext w
    by_cases hw : w = 0
    · simp [kernelCore, hw, hnm, s]
    · simp only [kernelCore, if_neg hw]
      have hint_s : ∀ r ≤ 2 * (n + 1), Integrable (iteratedFDeriv ℝ r s) volume := by
        intro r _
        obtain ⟨C, _, hCbd⟩ := norm_iteratedFDeriv_resolventSymbol_le hP hlam r
        have hmeas : AEStronglyMeasurable (iteratedFDeriv ℝ r s) volume :=
          (hs_sm.continuous_iteratedFDeriv (natCast_le_infty r)).aestronglyMeasurable
        have hr_gt : n < P.totalDegree + r := by omega
        refine ((integrable_one_add_norm_pow hr_gt).const_mul C).mono' hmeas
          (Eventually.of_forall hCbd)
      rw [fourier_iterLaplacian (n + 1) hs_sm hint_s w, ← mul_assoc]
      simp only [lapSymbolInv]
      rw [inv_mul_cancel₀ (lapSymbol_ne_zero (n + 1) hw), one_mul]
  rw [heq]
  refine Real.contDiff_fourier (N := (k : ℕ∞)) fun j hj => ?_
  have hjk : j ≤ k := by exact_mod_cast hj
  obtain ⟨C, _, hCbd⟩ := norm_iteratedFDeriv_resolventSymbol_le hP hlam 0
  have hCbd' : ∀ ξ : Space n,
      ‖iteratedFDeriv ℝ (0 + 2 * 0) s ξ‖ ≤ C * ((1 + ‖ξ‖) ^ (P.totalDegree + (0 + 2 * 0)))⁻¹ := by
    simpa [s] using hCbd
  have h1 := integrable_pow_mul_iteratedFDeriv_iterLaplacian (n := n) (m := P.totalDegree)
    (M := 0) (p := j) (q := 0) hs_sm ⟨C, hCbd'⟩ (by omega)
  simpa [iterLaplacian, norm_iteratedFDeriv_zero] using h1

/-!
## Section 6: Local singularity bounds, integrability of `K`, and Schwartz pairing
-/

private lemma kernelCore_local_bound {n : ℕ} (hn : 0 < n) {P : MvPolynomial (Fin n) ℝ}
    (hP : StronglyElliptic P) {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : Space n, w ≠ 0 → ‖w‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (kernelCore P lam) w‖ ≤ C * localBound P.totalDegree (n + k) ‖w‖ := by
  let m := P.totalDegree
  let M : ℕ := n + k + 1
  have hM : n + 1 ≤ M := by omega
  let s := resolventSymbol P lam
  have hs_sm : ContDiff ℝ ∞ s := resolventSymbol_contDiff hP hlam
  -- Uniform derivative bounds on s and (1 - cutoff R)
  choose Cs hCs hCs_bd using fun r : ℕ => norm_iteratedFDeriv_resolventSymbol_le hP hlam r
  choose B1 hB1 hB1_bd using fun j : ℕ => norm_iteratedFDeriv_one_sub_cutoff_le (n := n) j
  let C_s2 : ℝ := ∑ j ∈ Finset.range (2 * M + 1),
    ((2 * M).choose j : ℝ) * B1 j * Cs (2 * M - j)
  have hC_s2_nn : 0 ≤ C_s2 :=
    Finset.sum_nonneg fun j _ => by have := hB1 j; have := hCs (2 * M - j); positivity
  -- Tail constants for α_i = m + 2*M + i - k > n
  have htail_ex : ∀ i : Fin (k + 1), ∃ T : ℝ, 0 < T ∧ ∀ R : ℝ, 1 ≤ R →
      ∫ ξ in (Metric.ball (0 : Space n) R)ᶜ,
        ((1 + ‖ξ‖) ^ (m + 2 * M - (k - i.1)))⁻¹ ∂volume ≤
          T * R ^ ((n : ℝ) - ((m + 2 * M - (k - i.1) : ℕ) : ℝ)) := by
    intro i
    exact integral_tail_one_add_norm_le (n := n) (α := m + 2 * M - (k - i.1)) (by omega)
  choose T hT hT_bd using htail_ex
  choose A hA hA_bd using fun i : Fin (k + 1) => norm_iteratedFDeriv_lapSymbolInv_le (n := n) M i.1
  obtain ⟨C_ball, hC_ball, hball_bd⟩ := integral_ball_one_add_norm_le hn m k
  let C_low : ℝ := (2 * π) ^ k * Cs 0 * C_ball
  let C_high : ℝ := ∑ i : Fin (k + 1),
    (k.choose i.1 : ℝ) * A i * ((2 * π) ^ (k - i.1) * ((n : ℝ) ^ M * C_s2) * T i)
  have hC_low_nn : 0 ≤ C_low := by have := hCs 0; positivity
  have hC_high_nn : 0 ≤ C_high :=
    Finset.sum_nonneg fun i _ => by have := hA i; have := hT i; positivity
  refine ⟨C_low + C_high + 1, by linarith, fun w hw hw1 => ?_⟩
  have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw
  let R : ℝ := ‖w‖⁻¹
  have hR1 : 1 ≤ R := (one_le_inv₀ hwp).mpr hw1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  -- Split s = s₁ + s₂ at frequency scale R = ‖w‖⁻¹
  let s₁ : Space n → ℂ := fun ξ => cutoff R ξ * s ξ
  let s₂ : Space n → ℂ := fun ξ => ((1 : ℂ) - cutoff R ξ) * s ξ
  have hs₁_sm : ContDiff ℝ ∞ s₁ := (cutoff_contDiff R).mul hs_sm
  have hs₂_sm : ContDiff ℝ ∞ s₂ := (contDiff_const.sub (cutoff_contDiff R)).mul hs_sm
  have hs_split : s = fun ξ => s₁ ξ + s₂ ξ := by ext ξ; dsimp only [s₁, s₂]; ring
  have hs₁_supp : HasCompactSupport s₁ := (cutoff_hasCompactSupport hRpos).mul_right
  -- s₁ and all its derivatives have compact support, hence integrable
  have hs₁_deriv_int : ∀ r : ℕ, Integrable (iteratedFDeriv ℝ r s₁) volume := by
    intro r
    exact (hs₁_sm.continuous_iteratedFDeriv (natCast_le_infty r)).integrable_of_hasCompactSupport
      (hs₁_supp.iteratedFDeriv r)
  have hs₁_pow_int : ∀ j : ℕ, Integrable (fun ξ : Space n => ‖ξ‖ ^ j * ‖s₁ ξ‖) volume := by
    intro j
    have hcont : Continuous (fun ξ : Space n => ‖ξ‖ ^ j * ‖s₁ ξ‖) :=
      (continuous_norm.pow j).mul hs₁_sm.continuous.norm
    have hcs : HasCompactSupport (fun ξ : Space n => ‖ξ‖ ^ j * ‖s₁ ξ‖) :=
      hs₁_supp.norm.mul_left
    exact hcont.integrable_of_hasCompactSupport hcs
  -- Derivative bound on s₂
  have hs₂_bd : ∀ ξ : Space n,
      ‖iteratedFDeriv ℝ (2 * M) s₂ ξ‖ ≤ C_s2 * ((1 + ‖ξ‖) ^ (m + 2 * M))⁻¹ := by
    intro ξ
    exact norm_iteratedFDeriv_mul_decay (contDiff_const.sub (cutoff_contDiff R)) hs_sm
      (fun j _ => (hB1 j).le) (fun j _ => (hCs j).le)
      (fun j _ η => hB1_bd j R hR1 η) (fun j _ η => hCs_bd j η) ξ
  -- s₂ vanishes on ball 0 R, hence iterLaplacian M s₂ vanishes on ball 0 R
  have hs₂_zero_ball : EqOn s₂ (fun _ => 0) (Metric.ball 0 R) := by
    intro ξ hξ
    rw [Metric.mem_ball, dist_zero_right] at hξ
    simp only [s₂, cutoff_eq_one hRpos hξ.le, sub_self, zero_mul]
  have hlap_s₂_zero : EqOn (iterLaplacian M s₂) (fun _ => 0) (Metric.ball 0 R) := by
    have h1 := iterLaplacian_eq_of_eqOn_open M Metric.isOpen_ball hs₂_zero_ball
    rwa [iterLaplacian_zero M] at h1
  -- Smoothness and integrability of iterLaplacian M s₂
  have hlap_s₂_pow_int : ∀ j ≤ k,
      Integrable (fun ξ : Space n => ‖ξ‖ ^ j * ‖iterLaplacian M s₂ ξ‖) volume := by
    intro j hj
    have hs₂_bd' : ∀ ξ : Space n,
        ‖iteratedFDeriv ℝ (0 + 2 * M) s₂ ξ‖ ≤ C_s2 * ((1 + ‖ξ‖) ^ (m + (0 + 2 * M)))⁻¹ := fun ξ => by
      rw [norm_iteratedFDeriv_congr_order (Nat.zero_add (2 * M)), Nat.zero_add]
      exact hs₂_bd ξ
    have h1 := integrable_pow_mul_iteratedFDeriv_iterLaplacian (n := n) (m := m) (M := M)
      (p := j) (q := 0) hs₂_sm ⟨C_s2, hs₂_bd'⟩ (by omega)
    simpa [norm_iteratedFDeriv_zero] using h1
  have hlap_s₁_int : Integrable (iterLaplacian M s₁) volume :=
    (contDiff_iterLaplacian M hs₁_sm).continuous.integrable_of_hasCompactSupport (by
      have h0 : EqOn s₁ (fun _ => 0) (Metric.closedBall 0 (2 * R))ᶜ := by
        intro ξ hξ
        rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hξ
        simp only [s₁, cutoff_eq_zero hRpos hξ.le, zero_mul]
      have h1 := iterLaplacian_eq_of_eqOn_open M Metric.isClosed_closedBall.isOpen_compl h0
      rw [iterLaplacian_zero M] at h1
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R)) ?_
      intro ξ hξ
      by_contra hnot
      exact hξ (h1 hnot))
  have hlap_s₂_int : Integrable (iterLaplacian M s₂) volume := by
    have h0 := hlap_s₂_pow_int 0 (Nat.zero_le k)
    have hmeas : AEStronglyMeasurable (iterLaplacian M s₂) volume :=
      (contDiff_iterLaplacian M hs₂_sm).continuous.aestronglyMeasurable
    refine h0.mono' hmeas (Eventually.of_forall fun ξ => by simp)
  -- On {0}ᶜ, kernelCore P lam y = 𝓕 s₁ y + lapSymbolInv M y * 𝓕 (iterLaplacian M s₂) y
  have hdecomp : EqOn (kernelCore P lam)
      (fun y => 𝓕 s₁ y + lapSymbolInv M y * 𝓕 (iterLaplacian M s₂) y) ({0}ᶜ) := by
    intro y hy
    rw [kernelCore_eq_of_ge hP hlam hM hy]
    have hlap_add : iterLaplacian M s =
        fun ξ => iterLaplacian M s₁ ξ + iterLaplacian M s₂ ξ := by
      rw [hs_split]
      exact iterLaplacian_add M hs₁_sm hs₂_sm
    have hf_add : 𝓕 (iterLaplacian M s) y =
        𝓕 (iterLaplacian M s₁) y + 𝓕 (iterLaplacian M s₂) y := by
      rw [hlap_add]
      exact fourier_add hlap_s₁_int hlap_s₂_int y
    rw [hf_add, mul_add]
    congr 1
    rw [fourier_iterLaplacian M hs₁_sm (fun r _ => hs₁_deriv_int r) y, ← mul_assoc]
    simp only [lapSymbolInv]
    rw [inv_mul_cancel₀ (lapSymbol_ne_zero M hy), one_mul]
  have hf1_sm : ContDiff ℝ k (𝓕 s₁) :=
    Real.contDiff_fourier (N := (k : ℕ∞)) fun j _ => hs₁_pow_int j
  have hf2_sm : ContDiff ℝ k (𝓕 (iterLaplacian M s₂)) :=
    Real.contDiff_fourier (N := (k : ℕ∞)) fun j hj => hlap_s₂_pow_int j (by exact_mod_cast hj)
  have hU : IsOpen ({(0 : Space n)}ᶜ) := isOpen_compl_singleton
  have h_tri : ‖iteratedFDeriv ℝ k (kernelCore P lam) w‖ ≤
      ‖iteratedFDeriv ℝ k (𝓕 s₁) w‖ +
        ‖iteratedFDeriv ℝ k (fun y => lapSymbolInv M y * 𝓕 (iterLaplacian M s₂) y) w‖ := by
    rw [← iteratedFDerivWithin_of_isOpen k hU hw,
      iteratedFDerivWithin_congr hdecomp hw k,
      fun_iteratedFDerivWithin_add_apply
        (hf1_sm.contDiffOn.contDiffWithinAt hw)
        (((lapSymbolInv_contDiffOn M).of_le (natCast_le_infty k)).mul
          hf2_sm.contDiffOn |>.contDiffWithinAt hw)
        hU.uniqueDiffOn hw,
      iteratedFDerivWithin_of_isOpen k hU hw,
      iteratedFDerivWithin_of_isOpen k hU hw]
    exact norm_add_le _ _
  -- Part A: bound `‖iteratedFDeriv ℝ k (𝓕 s₁) w‖ ≤ C_low * localBound m (n + k) ‖w‖`
  have hPartA : ‖iteratedFDeriv ℝ k (𝓕 s₁) w‖ ≤ C_low * localBound m (n + k) ‖w‖ := by
    rw [Real.iteratedFDeriv_fourier (N := (k : ℕ∞))
      (fun j _ => hs₁_pow_int j) hs₁_sm.continuous.aestronglyMeasurable le_rfl]
    refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans ?_
    have hnorm_le : ∀ ξ : Space n,
        ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) s₁ ξ k‖ ≤
          (2 * π) ^ k * ‖ξ‖ ^ k * ‖s₁ ξ‖ := by
      intro ξ
      refine (VectorFourier.norm_fourierPowSMulRight_le (innerSL ℝ) s₁ ξ k).trans ?_
      have hle_pi : 2 * π * ‖innerSL (E := Space n) ℝ‖ ≤ 2 * π := by
        calc 2 * π * ‖innerSL (E := Space n) ℝ‖ ≤ 2 * π * 1 :=
              mul_le_mul_of_nonneg_left (norm_innerSL_le _) (by positivity)
          _ = 2 * π := mul_one _
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle_pi k) (by positivity))
        (norm_nonneg _)
    have hzero_out : ∀ ξ ∉ Metric.closedBall (0 : Space n) (2 * R),
        ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) s₁ ξ k‖ = 0 := by
      intro ξ hξ
      rw [mem_closedBall_zero_iff, not_le] at hξ
      have hs1z : s₁ ξ = 0 := by simp [s₁, cutoff_eq_zero hRpos hξ.le]
      exact le_antisymm ((hnorm_le ξ).trans (by simp [hs1z])) (norm_nonneg _)
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_out]
    have hint_rhs : IntegrableOn (fun ξ : Space n =>
        (2 * π) ^ k * Cs 0 * (1 + ‖ξ‖) ^ ((k : ℝ) - (m : ℝ)))
        (Metric.closedBall (0 : Space n) (2 * R)) volume := by
      have hcont : Continuous (fun ξ : Space n =>
          (2 * π) ^ k * Cs 0 * (1 + ‖ξ‖) ^ ((k : ℝ) - (m : ℝ))) :=
        continuous_const.mul (Continuous.rpow_const (continuous_const.add continuous_norm)
          fun ξ => Or.inl (by positivity))
      exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (2 * R))
    have hint_lhs : IntegrableOn
        (fun ξ : Space n => ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) s₁ ξ k‖)
        (Metric.closedBall (0 : Space n) (2 * R)) volume :=
      (VectorFourier.integrable_fourierPowSMulRight (innerSL ℝ) (hs₁_pow_int k)
        hs₁_sm.continuous.aestronglyMeasurable).norm.integrableOn
    have hstep : ∫ ξ in Metric.closedBall (0 : Space n) (2 * R),
        ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) s₁ ξ k‖ ∂volume ≤
        ∫ ξ in Metric.closedBall (0 : Space n) (2 * R),
          (2 * π) ^ k * Cs 0 * (1 + ‖ξ‖) ^ ((k : ℝ) - (m : ℝ)) ∂volume := by
      refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_closedBall fun ξ _ => ?_
      refine (hnorm_le ξ).trans ?_
      have hs1_bd : ‖s₁ ξ‖ ≤ Cs 0 * ((1 + ‖ξ‖) ^ m)⁻¹ := by
        dsimp only [s₁]
        rw [norm_mul]
        have h0 := hCs_bd 0 ξ
        simp only [norm_iteratedFDeriv_zero, add_zero] at h0
        exact (mul_le_mul_of_nonneg_right (norm_cutoff_le_one R ξ) (norm_nonneg _)).trans
          (by rwa [one_mul])
      have hξk : ‖ξ‖ ^ k ≤ (1 + ‖ξ‖) ^ k := by gcongr; linarith
      have hpow_eq : (1 + ‖ξ‖) ^ k * ((1 + ‖ξ‖) ^ m)⁻¹ = (1 + ‖ξ‖) ^ ((k : ℝ) - (m : ℝ)) := by
        rw [Real.rpow_sub (by positivity), Real.rpow_natCast, Real.rpow_natCast, div_eq_mul_inv]
      calc (2 * π) ^ k * ‖ξ‖ ^ k * ‖s₁ ξ‖
          ≤ (2 * π) ^ k * (1 + ‖ξ‖) ^ k * (Cs 0 * ((1 + ‖ξ‖) ^ m)⁻¹) := by
            have := hCs 0; gcongr
        _ = (2 * π) ^ k * Cs 0 * ((1 + ‖ξ‖) ^ k * ((1 + ‖ξ‖) ^ m)⁻¹) := by ring
        _ = (2 * π) ^ k * Cs 0 * (1 + ‖ξ‖) ^ ((k : ℝ) - (m : ℝ)) := by rw [hpow_eq]
    refine hstep.trans ?_
    rw [integral_const_mul]
    have hRinv : R⁻¹ = ‖w‖ := inv_inv ‖w‖
    calc (2 * π) ^ k * Cs 0 *
          ∫ ξ in Metric.closedBall (0 : Space n) (2 * R),
            (1 + ‖ξ‖) ^ ((k : ℝ) - (m : ℝ)) ∂volume
        ≤ (2 * π) ^ k * Cs 0 * (C_ball * localBound m (n + k) R⁻¹) := by
          have := hCs 0; gcongr; exact hball_bd R hR1
      _ = C_low * localBound m (n + k) ‖w‖ := by rw [hRinv]; dsimp only [C_low]; ring
  -- Part B: bound `‖iteratedFDeriv ℝ k (lapSymbolInv M * 𝓕 (iterLaplacian M s₂)) w‖`
  have hPartB : ‖iteratedFDeriv ℝ k (fun y => lapSymbolInv M y * 𝓕 (iterLaplacian M s₂) y) w‖ ≤
      C_high * localBound m (n + k) ‖w‖ := by
    rw [← iteratedFDerivWithin_of_isOpen k hU hw]
    refine (norm_iteratedFDerivWithin_mul_le
      ((lapSymbolInv_contDiffOn M).of_le (natCast_le_infty k))
      hf2_sm.contDiffOn hU.uniqueDiffOn hw le_rfl).trans ?_
    rw [sum_range_eq_sum_fin, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [iteratedFDerivWithin_of_isOpen i.1 hU hw,
      iteratedFDerivWithin_of_isOpen (k - i.1) hU hw]
    have h1 : ‖iteratedFDeriv ℝ i.1 (lapSymbolInv M) w‖ ≤ A i * (‖w‖ ^ (2 * M + i.1))⁻¹ :=
      hA_bd i w hw
    have h2 : ‖iteratedFDeriv ℝ (k - i.1) (𝓕 (iterLaplacian M s₂)) w‖ ≤
        (2 * π) ^ (k - i.1) * ((n : ℝ) ^ M * C_s2) * T i *
          R ^ ((n : ℝ) - ((m + 2 * M - (k - i.1) : ℕ) : ℝ)) := by
      rw [Real.iteratedFDeriv_fourier (N := (k : ℕ∞))
        (fun j hj => hlap_s₂_pow_int j (by exact_mod_cast hj))
        (contDiff_iterLaplacian M hs₂_sm).continuous.aestronglyMeasurable
        (by exact_mod_cast Nat.sub_le k i.1)]
      refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans ?_
      have hnorm_le : ∀ ξ : Space n,
          ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) (iterLaplacian M s₂) ξ (k - i.1)‖ ≤
            (2 * π) ^ (k - i.1) * ‖ξ‖ ^ (k - i.1) * ‖iterLaplacian M s₂ ξ‖ := by
        intro ξ
        refine (VectorFourier.norm_fourierPowSMulRight_le (innerSL ℝ)
          (iterLaplacian M s₂) ξ (k - i.1)).trans ?_
        have hle_pi : 2 * π * ‖innerSL (E := Space n) ℝ‖ ≤ 2 * π := by
          calc 2 * π * ‖innerSL (E := Space n) ℝ‖ ≤ 2 * π * 1 :=
                mul_le_mul_of_nonneg_left (norm_innerSL_le _) (by positivity)
            _ = 2 * π := mul_one _
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hle_pi _) (by positivity))
          (norm_nonneg _)
      have hzero_in : ∀ ξ ∉ (Metric.ball (0 : Space n) R)ᶜ,
          ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) (iterLaplacian M s₂) ξ (k - i.1)‖ = 0 := by
        intro ξ hξ
        rw [mem_compl_iff, not_not] at hξ
        have hz := hlap_s₂_zero hξ
        exact le_antisymm ((hnorm_le ξ).trans (by simp [hz])) (norm_nonneg _)
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero_in]
      have hint_lhs : IntegrableOn
          (fun ξ : Space n =>
            ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) (iterLaplacian M s₂) ξ (k - i.1)‖)
          (Metric.ball (0 : Space n) R)ᶜ volume :=
        (VectorFourier.integrable_fourierPowSMulRight (innerSL ℝ)
          (hlap_s₂_pow_int (k - i.1) (Nat.sub_le k i.1))
          (contDiff_iterLaplacian M hs₂_sm).continuous.aestronglyMeasurable).norm.integrableOn
      have hint_rhs : IntegrableOn
          (fun ξ : Space n =>
            (2 * π) ^ (k - i.1) * ((n : ℝ) ^ M * C_s2) *
              ((1 + ‖ξ‖) ^ (m + 2 * M - (k - i.1)))⁻¹)
          (Metric.ball (0 : Space n) R)ᶜ volume :=
        ((integrable_one_add_norm_pow (n := n) (r := m + 2 * M - (k - i.1)) (by omega)).const_mul
          _).integrableOn
      have hmono : ∫ ξ in (Metric.ball (0 : Space n) R)ᶜ,
          ‖VectorFourier.fourierPowSMulRight (innerSL ℝ) (iterLaplacian M s₂) ξ (k - i.1)‖ ∂volume ≤
          ∫ ξ in (Metric.ball (0 : Space n) R)ᶜ,
            (2 * π) ^ (k - i.1) * ((n : ℝ) ^ M * C_s2) *
              ((1 + ‖ξ‖) ^ (m + 2 * M - (k - i.1)))⁻¹ ∂volume := by
        refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_ball.compl fun ξ _ => ?_
        refine (hnorm_le ξ).trans ?_
        have hlap_bd : ‖iterLaplacian M s₂ ξ‖ ≤
            (n : ℝ) ^ M * C_s2 * ((1 + ‖ξ‖) ^ (m + 2 * M))⁻¹ := by
          have h0 := norm_iteratedFDeriv_iterLaplacian_le M hs₂_sm 0 ξ
          rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_congr_order (Nat.zero_add (2 * M))] at h0
          exact h0.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hs₂_bd ξ) (by positivity))
        have hξp : ‖ξ‖ ^ (k - i.1) ≤ (1 + ‖ξ‖) ^ (k - i.1) := by gcongr; linarith
        have hexp : (k - i.1) + (m + 2 * M - (k - i.1)) = m + 2 * M := by omega
        have hpow_c : (1 + ‖ξ‖) ^ (k - i.1) * ((1 + ‖ξ‖) ^ (m + 2 * M))⁻¹ =
            ((1 + ‖ξ‖) ^ (m + 2 * M - (k - i.1)))⁻¹ := by
          conv_lhs => rw [← hexp]
          rw [pow_add, mul_inv, ← mul_assoc,
            mul_inv_cancel₀ (pow_ne_zero _ (by positivity)), one_mul]
        calc (2 * π) ^ (k - i.1) * ‖ξ‖ ^ (k - i.1) * ‖iterLaplacian M s₂ ξ‖
            ≤ (2 * π) ^ (k - i.1) * (1 + ‖ξ‖) ^ (k - i.1) *
                ((n : ℝ) ^ M * C_s2 * ((1 + ‖ξ‖) ^ (m + 2 * M))⁻¹) :=
              mul_le_mul
                (mul_le_mul_of_nonneg_left hξp (by positivity))
                hlap_bd (norm_nonneg _) (by positivity)
          _ = (2 * π) ^ (k - i.1) * ((n : ℝ) ^ M * C_s2) *
                ((1 + ‖ξ‖) ^ (k - i.1) * ((1 + ‖ξ‖) ^ (m + 2 * M))⁻¹) := by ring
          _ = _ := by rw [hpow_c]
      refine hmono.trans ?_
      rw [integral_const_mul]
      calc (2 * π) ^ (k - i.1) * ((n : ℝ) ^ M * C_s2) *
            ∫ ξ in (Metric.ball (0 : Space n) R)ᶜ,
              ((1 + ‖ξ‖) ^ (m + 2 * M - (k - i.1)))⁻¹ ∂volume
          ≤ (2 * π) ^ (k - i.1) * ((n : ℝ) ^ M * C_s2) *
              (T i * R ^ ((n : ℝ) - ((m + 2 * M - (k - i.1) : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (hT_bd i R hR1)
              (mul_nonneg (by positivity) (mul_nonneg (by positivity) hC_s2_nn))
        _ = (2 * π) ^ (k - i.1) * ((n : ℝ) ^ M * C_s2) * T i *
              R ^ ((n : ℝ) - ((m + 2 * M - (k - i.1) : ℕ) : ℝ)) := by ring
    -- Cancel powers: `(‖w‖ ^ (2*M + i))⁻¹ * R ^ (n - (m + 2*M - (k - i))) = ‖w‖ ^ (m - (n + k))`
    have hcancel : (‖w‖ ^ (2 * M + i.1))⁻¹ *
        R ^ ((n : ℝ) - ((m + 2 * M - (k - i.1) : ℕ) : ℝ)) =
        ‖w‖ ^ ((m : ℝ) - ((n + k : ℕ) : ℝ)) := by
      dsimp only [R]
      rw [Real.inv_rpow hwp.le, ← Real.rpow_neg hwp.le, ← Real.rpow_natCast ‖w‖ (2 * M + i.1),
        ← Real.rpow_neg hwp.le, ← Real.rpow_add hwp]
      congr 1
      have hsub : k - i.1 ≤ m + 2 * M := by omega
      have hsub' : i.1 ≤ k := Nat.lt_succ_iff.mp i.2
      rw [Nat.cast_sub hsub, Nat.cast_sub hsub']
      push_cast
      ring
    have hpow_le_loc : ‖w‖ ^ ((m : ℝ) - ((n + k : ℕ) : ℝ)) ≤ localBound m (n + k) ‖w‖ := by
      unfold localBound
      split_ifs with h1 h2
      · exact le_rfl
      · have hexp : (m : ℝ) - ((n + k : ℕ) : ℝ) = 0 := by rw [h2]; ring
        rw [hexp, Real.rpow_zero]
        linarith [abs_nonneg (Real.log ‖w‖)]
      · have hgt : ((n + k : ℕ) : ℝ) ≤ (m : ℝ) := by
          have : n + k ≤ m := Nat.le_of_not_lt h1
          exact_mod_cast this
        exact Real.rpow_le_one hwp.le hw1 (sub_nonneg.mpr hgt)
    calc (k.choose i.1 : ℝ) * ‖iteratedFDeriv ℝ i.1 (lapSymbolInv M) w‖ *
          ‖iteratedFDeriv ℝ (k - i.1) (𝓕 (iterLaplacian M s₂)) w‖
        ≤ (k.choose i.1 : ℝ) * (A i * (‖w‖ ^ (2 * M + i.1))⁻¹) *
            ((2 * π) ^ (k - i.1) * ((n : ℝ) ^ M * C_s2) * T i *
              R ^ ((n : ℝ) - ((m + 2 * M - (k - i.1) : ℕ) : ℝ))) := by
          have := hA i; have := hT i
          gcongr
      _ = (k.choose i.1 : ℝ) * A i * ((2 * π) ^ (k - i.1) * ((n : ℝ) ^ M * C_s2) * T i) *
            ((‖w‖ ^ (2 * M + i.1))⁻¹ *
              R ^ ((n : ℝ) - ((m + 2 * M - (k - i.1) : ℕ) : ℝ))) := by ring
      _ = (k.choose i.1 : ℝ) * A i * ((2 * π) ^ (k - i.1) * ((n : ℝ) ^ M * C_s2) * T i) *
            ‖w‖ ^ ((m : ℝ) - ((n + k : ℕ) : ℝ)) := by rw [hcancel]
      _ ≤ (k.choose i.1 : ℝ) * A i * ((2 * π) ^ (k - i.1) * ((n : ℝ) ^ M * C_s2) * T i) *
            localBound m (n + k) ‖w‖ := by
          have := hA i; have := hT i
          gcongr
  have hloc_nn : 0 ≤ localBound m (n + k) ‖w‖ := by
    unfold localBound
    split_ifs
    · exact Real.rpow_nonneg hwp.le _
    · positivity
    · exact zero_le_one
  calc ‖iteratedFDeriv ℝ k (kernelCore P lam) w‖
      ≤ C_low * localBound m (n + k) ‖w‖ + C_high * localBound m (n + k) ‖w‖ :=
        h_tri.trans (add_le_add hPartA hPartB)
    _ = (C_low + C_high) * localBound m (n + k) ‖w‖ := by ring
    _ ≤ (C_low + C_high + 1) * localBound m (n + k) ‖w‖ :=
        mul_le_mul_of_nonneg_right (by linarith) hloc_nn

/-- Transferring derivative bounds from `kernelCore` to `kernel x = kernelCore (c • x)`. -/
private def scaleCLM (n : ℕ) : Space n →L[ℝ] Space n :=
  (-(1 / (2 * π)) : ℝ) • ContinuousLinearMap.id ℝ (Space n)

private lemma scaleCLM_apply {n : ℕ} (x : Space n) :
    scaleCLM n x = (-(1 / (2 * π)) : ℝ) • x := rfl

private lemma norm_scaleCLM_le (n : ℕ) : ‖scaleCLM n‖ ≤ 1 / (2 * π) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  rw [scaleCLM_apply, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]

private lemma kernel_eq_comp {n : ℕ} (P : MvPolynomial (Fin n) ℝ) (lam : ℝ) :
    kernel P lam = kernelCore P lam ∘ scaleCLM n := rfl

private lemma scaleCLM_ne_zero {n : ℕ} {x : Space n} (hx : x ≠ 0) : scaleCLM n x ≠ 0 := by
  rw [scaleCLM_apply]
  exact smul_ne_zero (neg_ne_zero.mpr (by positivity)) hx

private lemma scaleCLM_preimage_compl_zero (n : ℕ) :
    (scaleCLM n) ⁻¹' ({0}ᶜ) = ({0}ᶜ : Set (Space n)) := by
  ext x
  simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
  constructor
  · intro h hx; exact h (by simp [hx, scaleCLM_apply])
  · exact scaleCLM_ne_zero

private lemma kernel_contDiffOn {n : ℕ} {P : MvPolynomial (Fin n) ℝ} (hP : StronglyElliptic P)
    {lam : ℝ} (hlam : lam ≠ 0) :
    ContDiffOn ℝ ∞ (kernel P lam) ({0}ᶜ) := by
  rw [kernel_eq_comp]
  exact (kernelCore_contDiffOn hP hlam).comp (scaleCLM n).contDiff.contDiffOn
    fun _ hx => scaleCLM_ne_zero hx

private lemma norm_iteratedFDeriv_kernel_le {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : StronglyElliptic P) {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) {x : Space n} (hx : x ≠ 0) :
    ‖iteratedFDeriv ℝ k (kernel P lam) x‖ ≤
      (1 / (2 * π)) ^ k * ‖iteratedFDeriv ℝ k (kernelCore P lam) (scaleCLM n x)‖ := by
  have hU : IsOpen ({(0 : Space n)}ᶜ) := isOpen_compl_singleton
  have hpre : (scaleCLM n) ⁻¹' ({0}ᶜ) = ({0}ᶜ : Set (Space n)) := scaleCLM_preimage_compl_zero n
  have hpre_ud : UniqueDiffOn ℝ ((scaleCLM n) ⁻¹' ({0}ᶜ)) := by
    rw [hpre]
    exact hU.uniqueDiffOn
  have h1 := (scaleCLM n).iteratedFDerivWithin_comp_right (kernelCore_contDiffOn hP hlam)
    hU.uniqueDiffOn hpre_ud (scaleCLM_ne_zero hx) (natCast_le_infty k)
  rw [hpre, iteratedFDerivWithin_of_isOpen k hU hx,
    iteratedFDerivWithin_of_isOpen k hU (scaleCLM_ne_zero hx)] at h1
  rw [kernel_eq_comp, h1]
  refine ((iteratedFDeriv ℝ k (kernelCore P lam) (scaleCLM n x)).norm_compContinuousLinearMap_le
    (fun _ => scaleCLM n)).trans ?_
  rw [Finset.prod_const, Finset.card_fin, mul_comm]
  gcongr
  exact norm_scaleCLM_le n

private lemma kernel_local_bound {n : ℕ} (hn : 0 < n) {P : MvPolynomial (Fin n) ℝ}
    (hP : StronglyElliptic P) {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n, x ≠ 0 → ‖x‖ ≤ 1 →
      ‖iteratedFDeriv ℝ k (kernel P lam) x‖ ≤ C * localBound P.totalDegree (n + k) ‖x‖ := by
  obtain ⟨C0, hC0, hbd0⟩ := kernelCore_local_bound hn hP hlam k
  have ha0 : (0 : ℝ) < 1 / (2 * π) := by positivity
  have ha1 : (1 / (2 * π) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  obtain ⟨C1, hC1, hloc⟩ := localBound_mul_le P.totalDegree (n + k) ha0 ha1
  refine ⟨(1 / (2 * π)) ^ k * C0 * C1, by positivity, fun x hx hx1 => ?_⟩
  have hwx : ‖scaleCLM n x‖ = (1 / (2 * π)) * ‖x‖ := by
    rw [scaleCLM_apply, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ha0]
  have hw1 : ‖scaleCLM n x‖ ≤ 1 := by rw [hwx]; nlinarith [norm_nonneg x]
  calc ‖iteratedFDeriv ℝ k (kernel P lam) x‖
      ≤ (1 / (2 * π)) ^ k * ‖iteratedFDeriv ℝ k (kernelCore P lam) (scaleCLM n x)‖ :=
        norm_iteratedFDeriv_kernel_le hP hlam k hx
    _ ≤ (1 / (2 * π)) ^ k * (C0 * localBound P.totalDegree (n + k) ‖scaleCLM n x‖) := by
        gcongr; exact hbd0 (scaleCLM n x) (scaleCLM_ne_zero hx) hw1
    _ ≤ (1 / (2 * π)) ^ k * (C0 * (C1 * localBound P.totalDegree (n + k) ‖x‖)) := by
        rw [hwx]; gcongr; exact hloc ‖x‖ (norm_pos_iff.mpr hx) hx1
    _ = (1 / (2 * π)) ^ k * C0 * C1 * localBound P.totalDegree (n + k) ‖x‖ := by ring

private lemma kernel_rapid_decay {n : ℕ} {P : MvPolynomial (Fin n) ℝ} (hP : StronglyElliptic P)
    {lam : ℝ} (hlam : lam ≠ 0) (k N : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Space n, 1 ≤ ‖x‖ →
      ‖iteratedFDeriv ℝ k (kernel P lam) x‖ ≤ C / ‖x‖ ^ N := by
  obtain ⟨C0, hC0, hbd0⟩ := kernelCore_rapid_decay hP hlam k N
  have ha0 : (0 : ℝ) < 1 / (2 * π) := by positivity
  refine ⟨(1 / (2 * π)) ^ k * C0 * (2 * π) ^ N, by positivity, fun x hx1 => ?_⟩
  have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hx1)
  have hwx : ‖scaleCLM n x‖ = (1 / (2 * π)) * ‖x‖ := by
    rw [scaleCLM_apply, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ha0]
  have hwr : (1 / (2 * π) : ℝ) ≤ ‖scaleCLM n x‖ := by
    rw [hwx]; exact le_mul_of_one_le_right ha0.le hx1
  calc ‖iteratedFDeriv ℝ k (kernel P lam) x‖
      ≤ (1 / (2 * π)) ^ k * ‖iteratedFDeriv ℝ k (kernelCore P lam) (scaleCLM n x)‖ :=
        norm_iteratedFDeriv_kernel_le hP hlam k hx0
    _ ≤ (1 / (2 * π)) ^ k * (C0 / ‖scaleCLM n x‖ ^ N) := by gcongr; exact hbd0 _ hwr
    _ = (1 / (2 * π)) ^ k * C0 * (2 * π) ^ N / ‖x‖ ^ N := by
        rw [hwx, mul_pow, one_div, inv_pow]
        have hpi : (2 * π) ≠ 0 := by positivity
        field_simp
        rw [← mul_pow, one_div_mul_cancel hpi, one_pow]

private lemma kernel_integrable {n : ℕ} (hn : 0 < n) {P : MvPolynomial (Fin n) ℝ}
    (hP : StronglyElliptic P) {lam : ℝ} (hlam : lam ≠ 0) :
    Integrable (kernel P lam) volume := by
  have hmeas : AEStronglyMeasurable (kernel P lam) volume := by
    have hcont : ContinuousOn (kernel P lam) ({0}ᶜ) := (kernel_contDiffOn hP hlam).continuousOn
    have h0 : (volume : Measure (Space n)) ({0} : Set (Space n)) = 0 := measure_singleton_zero hn
    have hmem : ({(0 : Space n)}ᶜ : Set (Space n)) ∈ ae (volume : Measure (Space n)) := by
      rw [mem_ae_iff, compl_compl]; exact h0
    have hres : (volume : Measure (Space n)).restrict ({(0 : Space n)}ᶜ) = volume :=
      Measure.restrict_eq_self_of_ae_mem hmem
    rw [← hres]
    exact hcont.aestronglyMeasurable isOpen_compl_singleton.measurableSet
  -- Show IntegrableOn closedBall 0 1 and IntegrableOn (closedBall 0 1)ᶜ
  have h_in : IntegrableOn (kernel P lam) (Metric.closedBall 0 1) volume := by
    obtain ⟨C, hC, hbd⟩ := kernel_local_bound hn hP hlam 0
    have hint_loc := (integrableOn_localBound_closedBall hn hP.1).const_mul C
    refine hint_loc.mono' hmeas.restrict ?_
    have h0ae : ∀ᵐ x ∂(volume.restrict (Metric.closedBall (0 : Space n) 1)),
        x ∈ Metric.closedBall (0 : Space n) 1 ∧ x ≠ 0 := by
      refine (ae_restrict_mem measurableSet_closedBall).and ?_
      rw [ae_restrict_iff' measurableSet_closedBall]
      have : ({0} : Set (Space n))ᶜ ∈ ae (volume : Measure (Space n)) := by
        rw [mem_ae_iff, compl_compl]; exact measure_singleton_zero hn
      filter_upwards [this] with x hx _
      exact hx
    filter_upwards [h0ae] with x ⟨hx1, hx0⟩
    rw [mem_closedBall_zero_iff] at hx1
    simpa [norm_iteratedFDeriv_zero] using hbd x hx0 hx1
  have h_out : IntegrableOn (kernel P lam) (Metric.closedBall 0 1)ᶜ volume := by
    obtain ⟨C, hC, hbd⟩ := kernel_rapid_decay hP hlam 0 (n + 1)
    have hint_tail := (integrable_one_add_norm_pow (n := n) (r := n + 1)
      (Nat.lt_succ_self n)).const_mul (C * (2 : ℝ) ^ (n + 1))
    refine hint_tail.integrableOn.mono' hmeas.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_closedBall.compl] with x hx
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hx
    have h1 := hbd x hx.le
    simp only [norm_iteratedFDeriv_zero] at h1
    refine h1.trans ?_
    have h2 : 1 + ‖x‖ ≤ 2 * ‖x‖ := by linarith
    calc C / ‖x‖ ^ (n + 1)
        = C * (2 : ℝ) ^ (n + 1) * ((2 * ‖x‖) ^ (n + 1))⁻¹ := by
          rw [mul_pow, mul_inv, div_eq_mul_inv]
          field_simp
      _ ≤ C * (2 : ℝ) ^ (n + 1) * ((1 + ‖x‖) ^ (n + 1))⁻¹ := by gcongr
  rw [← integrableOn_univ, ← union_compl_self (Metric.closedBall (0 : Space n) 1)]
  exact h_in.union h_out

private lemma kernel_contDiff_of_lt {n : ℕ} {P : MvPolynomial (Fin n) ℝ}
    (hP : StronglyElliptic P) {lam : ℝ} (hlam : lam ≠ 0) {k : ℕ} (hk : n + k < P.totalDegree) :
    ContDiff ℝ k (kernel P lam) := by
  rw [kernel_eq_comp]
  exact (kernelCore_contDiff_of_lt hP hlam hk).comp (scaleCLM n).contDiff

/-- Key uniform bound for cutoff approximants `K_R x = 𝓕 (cutoff R * s) (scaleCLM n x)`
for all `R ≥ 1` and `x ≠ 0` with `‖x‖ ≤ 1`. -/
private lemma kernelApprox_uniform_local_bound {n : ℕ} (hn : 0 < n) {P : MvPolynomial (Fin n) ℝ}
    (hP : StronglyElliptic P) {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : Space n, x ≠ 0 → ‖x‖ ≤ 1 →
      ‖𝓕 (fun ξ => cutoff R ξ * resolventSymbol P lam ξ) (scaleCLM n x)‖ ≤
        C * localBound P.totalDegree n ‖x‖ := by
  let m := P.totalDegree
  let N0 : ℕ := n + 1
  let s := resolventSymbol P lam
  have hs_sm : ContDiff ℝ ∞ s := resolventSymbol_contDiff hP hlam
  choose Cs hCs hCs_bd using fun r : ℕ => norm_iteratedFDeriv_resolventSymbol_le hP hlam r
  choose B0 hB0 hB0_bd using fun j : ℕ => norm_iteratedFDeriv_cutoff_le (n := n) j
  choose B1 hB1 hB1_bd using fun j : ℕ => norm_iteratedFDeriv_one_sub_cutoff_le (n := n) j
  -- Product bound for `(1 - cutoff R₀) * (cutoff R * s)`:
  -- First, `cutoff R * s` obeys `C_cut(r) * ((1 + ‖ξ‖)^(m + r))⁻¹` uniformly in `R ≥ 1`
  let C_cut : ℕ → ℝ := fun r =>
    ∑ j ∈ Finset.range (r + 1), (r.choose j : ℝ) * B0 j * Cs (r - j)
  have hC_cut_nn : ∀ r : ℕ, 0 ≤ C_cut r := fun r =>
    Finset.sum_nonneg fun j _ => by have := hB0 j; have := hCs (r - j); positivity
  let C_prod : ℝ := ∑ j ∈ Finset.range (2 * N0 + 1),
    ((2 * N0).choose j : ℝ) * B1 j * C_cut (2 * N0 - j)
  have hC_prod_nn : 0 ≤ C_prod :=
    Finset.sum_nonneg fun j _ => by
      have := hB1 j; have := hC_cut_nn (2 * N0 - j); positivity
  obtain ⟨C_ball, hC_ball, hball_bd⟩ := integral_ball_one_add_norm_le hn m 0
  obtain ⟨C_tail, hC_tail, htail_bd⟩ :=
    integral_tail_one_add_norm_le (n := n) (α := m + 2 * N0) (by omega)
  have ha0 : (0 : ℝ) < 1 / (2 * π) := by positivity
  have ha1 : (1 / (2 * π) : ℝ) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  obtain ⟨C_sc, hC_sc, hloc_sc⟩ := localBound_mul_le m n ha0 ha1
  let K_core : ℝ := Cs 0 * C_ball + ((4 * π ^ 2) ^ N0)⁻¹ * ((n : ℝ) ^ N0 * C_prod * C_tail) + 1
  have hK_core : 0 < K_core := by have := hCs 0; positivity
  refine ⟨K_core * C_sc, mul_pos hK_core hC_sc, fun R hR x hx hx1 => ?_⟩
  let w : Space n := scaleCLM n x
  have hw0 : w ≠ 0 := scaleCLM_ne_zero hx
  have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  have hwx : ‖w‖ = (1 / (2 * π)) * ‖x‖ := by
    dsimp only [w]
    rw [scaleCLM_apply, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ha0]
  have hw1 : ‖w‖ ≤ 1 := by rw [hwx]; nlinarith [norm_nonneg x]
  let R0 : ℝ := ‖w‖⁻¹
  have hR0_1 : 1 ≤ R0 := (one_le_inv₀ hwp).mpr hw1
  have hR0_pos : 0 < R0 := lt_of_lt_of_le zero_lt_one hR0_1
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  -- Split sR = cutoff R * s into sR₁ = cutoff R0 * sR and sR₂ = (1 - cutoff R0) * sR
  let sR : Space n → ℂ := fun ξ => cutoff R ξ * s ξ
  let sR₁ : Space n → ℂ := fun ξ => cutoff R0 ξ * sR ξ
  let sR₂ : Space n → ℂ := fun ξ => ((1 : ℂ) - cutoff R0 ξ) * sR ξ
  have hsR_sm : ContDiff ℝ ∞ sR := (cutoff_contDiff R).mul hs_sm
  have hsR₁_sm : ContDiff ℝ ∞ sR₁ := (cutoff_contDiff R0).mul hsR_sm
  have hsR₂_sm : ContDiff ℝ ∞ sR₂ := (contDiff_const.sub (cutoff_contDiff R0)).mul hsR_sm
  have hsR₁_cs : HasCompactSupport sR₁ := (cutoff_hasCompactSupport hR0_pos).mul_right
  have hsR₂_cs : HasCompactSupport sR₂ := ((cutoff_hasCompactSupport hRpos).mul_right).mul_left
  have hsR_split : sR = fun ξ => sR₁ ξ + sR₂ ξ := by ext ξ; dsimp only [sR₁, sR₂]; ring
  have hf_add : 𝓕 sR w = 𝓕 sR₁ w + 𝓕 sR₂ w := by
    rw [hsR_split]
    exact fourier_add
      (hsR₁_sm.continuous.integrable_of_hasCompactSupport hsR₁_cs)
      (hsR₂_sm.continuous.integrable_of_hasCompactSupport hsR₂_cs) w
  -- Bound 1: ‖𝓕 sR₁ w‖ ≤ Cs 0 * C_ball * localBound m n ‖w‖
  have hB_one : ‖𝓕 sR₁ w‖ ≤ Cs 0 * C_ball * localBound m n ‖w‖ := by
    refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans ?_
    have hz_out : ∀ ξ ∉ Metric.closedBall (0 : Space n) (2 * R0), ‖sR₁ ξ‖ = 0 := by
      intro ξ hξ
      rw [mem_closedBall_zero_iff, not_le] at hξ
      simp [sR₁, cutoff_eq_zero hR0_pos hξ.le]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz_out]
    have hint_lhs : IntegrableOn (fun ξ => ‖sR₁ ξ‖) (Metric.closedBall 0 (2 * R0)) volume :=
      (hsR₁_sm.continuous.integrable_of_hasCompactSupport hsR₁_cs).norm.integrableOn
    have hint_rhs : IntegrableOn
        (fun ξ : Space n => Cs 0 * (1 + ‖ξ‖) ^ ((0 : ℝ) - (m : ℝ)))
        (Metric.closedBall 0 (2 * R0)) volume := by
      have hcont : Continuous (fun ξ : Space n => Cs 0 * (1 + ‖ξ‖) ^ ((0 : ℝ) - (m : ℝ))) :=
        continuous_const.mul (Continuous.rpow_const (continuous_const.add continuous_norm)
          fun _ => Or.inl (by positivity))
      exact hcont.continuousOn.integrableOn_compact (isCompact_closedBall 0 (2 * R0))
    have hstep : ∫ ξ in Metric.closedBall (0 : Space n) (2 * R0), ‖sR₁ ξ‖ ∂volume ≤
        ∫ ξ in Metric.closedBall (0 : Space n) (2 * R0),
          Cs 0 * (1 + ‖ξ‖) ^ ((0 : ℝ) - (m : ℝ)) ∂volume := by
      refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_closedBall fun ξ _ => ?_
      dsimp only [sR₁, sR]
      rw [norm_mul, norm_mul, zero_sub, Real.rpow_neg (by positivity), Real.rpow_natCast]
      have h0 := hCs_bd 0 ξ
      simp only [norm_iteratedFDeriv_zero, add_zero] at h0
      calc ‖cutoff R0 ξ‖ * (‖cutoff R ξ‖ * ‖s ξ‖)
          ≤ 1 * (1 * (Cs 0 * ((1 + ‖ξ‖) ^ m)⁻¹)) := by
            gcongr
            · exact norm_cutoff_le_one R0 ξ
            · exact norm_cutoff_le_one R ξ
        _ = Cs 0 * ((1 + ‖ξ‖) ^ m)⁻¹ := by ring
    refine hstep.trans ?_
    rw [integral_const_mul]
    have hR0inv : R0⁻¹ = ‖w‖ := inv_inv ‖w‖
    calc Cs 0 * ∫ ξ in Metric.closedBall (0 : Space n) (2 * R0),
          (1 + ‖ξ‖) ^ ((0 : ℝ) - (m : ℝ)) ∂volume
        ≤ Cs 0 * (C_ball * localBound m (n + 0) R0⁻¹) := by
          have := hCs 0; gcongr
          simpa using hball_bd R0 hR0_1
      _ = Cs 0 * C_ball * localBound m n ‖w‖ := by rw [add_zero, hR0inv]; ring
  -- Bound 2: ‖𝓕 sR₂ w‖ via iterLaplacian N0 sR₂
  have hB_two : ‖𝓕 sR₂ w‖ ≤
      ((4 * π ^ 2) ^ N0)⁻¹ * ((n : ℝ) ^ N0 * C_prod * C_tail) * localBound m n ‖w‖ := by
    have hsR₂_deriv_int : ∀ r ≤ 2 * N0, Integrable (iteratedFDeriv ℝ r sR₂) volume :=
      fun r _ => (hsR₂_sm.continuous_iteratedFDeriv (natCast_le_infty r)).integrable_of_hasCompactSupport
        (hsR₂_cs.iteratedFDeriv r)
    have h_eq_lap : 𝓕 sR₂ w = lapSymbolInv N0 w * 𝓕 (iterLaplacian N0 sR₂) w := by
      rw [fourier_iterLaplacian N0 hsR₂_sm hsR₂_deriv_int w, ← mul_assoc]
      simp only [lapSymbolInv]
      rw [inv_mul_cancel₀ (lapSymbol_ne_zero N0 hw0), one_mul]
    rw [h_eq_lap, norm_mul]
    have hnorm_inv : ‖lapSymbolInv N0 w‖ = ((4 * π ^ 2) ^ N0)⁻¹ * (‖w‖ ^ (2 * N0))⁻¹ := by
      simp only [lapSymbolInv, lapSymbol, norm_inv, norm_pow, norm_mul, norm_neg,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
        Real.norm_of_nonneg Real.pi_pos.le]
      rw [mul_pow, ← pow_mul, mul_inv]
    have hsR_bd : ∀ r ≤ 2 * N0, ∀ ξ : Space n,
        ‖iteratedFDeriv ℝ r sR ξ‖ ≤ C_cut r * ((1 + ‖ξ‖) ^ (m + r))⁻¹ := by
      intro r _ ξ
      exact norm_iteratedFDeriv_mul_decay (cutoff_contDiff R) hs_sm
        (fun j _ => (hB0 j).le) (fun j _ => (hCs j).le)
        (fun j _ η => hB0_bd j R hR η) (fun j _ η => hCs_bd j η) ξ
    have hsR₂_bd : ∀ ξ : Space n,
        ‖iteratedFDeriv ℝ (2 * N0) sR₂ ξ‖ ≤ C_prod * ((1 + ‖ξ‖) ^ (m + 2 * N0))⁻¹ := by
      intro ξ
      exact norm_iteratedFDeriv_mul_decay (contDiff_const.sub (cutoff_contDiff R0)) hsR_sm
        (fun j _ => (hB1 j).le) (fun j _ => hC_cut_nn j)
        (fun j _ η => hB1_bd j R0 hR0_1 η) (fun j hj η => hsR_bd j hj η) ξ
    have hlap_zero : EqOn (iterLaplacian N0 sR₂) (fun _ => 0) (Metric.ball 0 R0) := by
      have h0 : EqOn sR₂ (fun _ => 0) (Metric.ball 0 R0) := by
        intro ξ hξ
        rw [Metric.mem_ball, dist_zero_right] at hξ
        simp [sR₂, cutoff_eq_one hR0_pos hξ.le]
      have h1 := iterLaplacian_eq_of_eqOn_open N0 Metric.isOpen_ball h0
      rwa [iterLaplacian_zero N0] at h1
    have hfour_bd : ‖𝓕 (iterLaplacian N0 sR₂) w‖ ≤
        (n : ℝ) ^ N0 * C_prod * C_tail * R0 ^ ((n : ℝ) - ((m + 2 * N0 : ℕ) : ℝ)) := by
      refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans ?_
      have hz_in : ∀ ξ ∉ (Metric.ball (0 : Space n) R0)ᶜ, ‖iterLaplacian N0 sR₂ ξ‖ = 0 := by
        intro ξ hξ
        rw [mem_compl_iff, not_not] at hξ
        rw [hlap_zero hξ, norm_zero]
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz_in]
      have hsR₂_bd0 : ∀ ξ : Space n,
          ‖iteratedFDeriv ℝ (0 + 2 * N0) sR₂ ξ‖ ≤ C_prod * ((1 + ‖ξ‖) ^ (m + (0 + 2 * N0)))⁻¹ := fun ξ => by
        rw [norm_iteratedFDeriv_congr_order (Nat.zero_add (2 * N0)), Nat.zero_add]
        exact hsR₂_bd ξ
      have hint_lhs : IntegrableOn (fun ξ => ‖iterLaplacian N0 sR₂ ξ‖)
          (Metric.ball 0 R0)ᶜ volume := by
        have h1 := integrable_pow_mul_iteratedFDeriv_iterLaplacian (n := n) (m := m) (M := N0)
          (p := 0) (q := 0) hsR₂_sm ⟨C_prod, hsR₂_bd0⟩ (by omega)
        simpa [norm_iteratedFDeriv_zero] using h1.integrableOn
      have hint_rhs : IntegrableOn
          (fun ξ : Space n => (n : ℝ) ^ N0 * C_prod * ((1 + ‖ξ‖) ^ (m + 2 * N0))⁻¹)
          (Metric.ball 0 R0)ᶜ volume :=
        ((integrable_one_add_norm_pow (n := n) (r := m + 2 * N0) (by omega)).const_mul
          _).integrableOn
      have hstep : ∫ ξ in (Metric.ball (0 : Space n) R0)ᶜ, ‖iterLaplacian N0 sR₂ ξ‖ ∂volume ≤
          ∫ ξ in (Metric.ball (0 : Space n) R0)ᶜ,
            (n : ℝ) ^ N0 * C_prod * ((1 + ‖ξ‖) ^ (m + 2 * N0))⁻¹ ∂volume := by
        refine setIntegral_mono_on hint_lhs hint_rhs measurableSet_ball.compl fun ξ _ => ?_
        have h0 := norm_iteratedFDeriv_iterLaplacian_le N0 hsR₂_sm 0 ξ
        rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_congr_order (Nat.zero_add (2 * N0))] at h0
        exact h0.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hsR₂_bd ξ) (by positivity))
      refine hstep.trans ?_
      rw [integral_const_mul]
      calc (n : ℝ) ^ N0 * C_prod *
            ∫ ξ in (Metric.ball (0 : Space n) R0)ᶜ,
              ((1 + ‖ξ‖) ^ (m + 2 * N0))⁻¹ ∂volume
          ≤ (n : ℝ) ^ N0 * C_prod *
              (C_tail * R0 ^ ((n : ℝ) - ((m + 2 * N0 : ℕ) : ℝ))) :=
            mul_le_mul_of_nonneg_left (htail_bd R0 hR0_1)
              (mul_nonneg (by positivity) hC_prod_nn)
        _ = (n : ℝ) ^ N0 * C_prod * C_tail *
              R0 ^ ((n : ℝ) - ((m + 2 * N0 : ℕ) : ℝ)) := by ring
    have hcancel : (‖w‖ ^ (2 * N0))⁻¹ * R0 ^ ((n : ℝ) - ((m + 2 * N0 : ℕ) : ℝ)) =
        ‖w‖ ^ ((m : ℝ) - (n : ℝ)) := by
      dsimp only [R0]
      rw [Real.inv_rpow hwp.le, ← Real.rpow_neg hwp.le, ← Real.rpow_natCast ‖w‖ (2 * N0),
        ← Real.rpow_neg hwp.le, ← Real.rpow_add hwp]
      congr 1; push_cast; ring
    have hpow_le_loc : ‖w‖ ^ ((m : ℝ) - (n : ℝ)) ≤ localBound m n ‖w‖ := by
      unfold localBound
      split_ifs with h1 h2
      · exact le_rfl
      · rw [h2, sub_self, Real.rpow_zero]; linarith [abs_nonneg (Real.log ‖w‖)]
      · have hgt : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_not_lt h1
        exact Real.rpow_le_one hwp.le hw1 (sub_nonneg.mpr hgt)
    rw [hnorm_inv]
    calc ((4 * π ^ 2) ^ N0)⁻¹ * (‖w‖ ^ (2 * N0))⁻¹ * ‖𝓕 (iterLaplacian N0 sR₂) w‖
        ≤ ((4 * π ^ 2) ^ N0)⁻¹ * (‖w‖ ^ (2 * N0))⁻¹ *
            ((n : ℝ) ^ N0 * C_prod * C_tail * R0 ^ ((n : ℝ) - ((m + 2 * N0 : ℕ) : ℝ))) := by
          gcongr
      _ = ((4 * π ^ 2) ^ N0)⁻¹ * ((n : ℝ) ^ N0 * C_prod * C_tail) *
            ((‖w‖ ^ (2 * N0))⁻¹ * R0 ^ ((n : ℝ) - ((m + 2 * N0 : ℕ) : ℝ))) := by ring
      _ = ((4 * π ^ 2) ^ N0)⁻¹ * ((n : ℝ) ^ N0 * C_prod * C_tail) *
            ‖w‖ ^ ((m : ℝ) - (n : ℝ)) := by rw [hcancel]
      _ ≤ ((4 * π ^ 2) ^ N0)⁻¹ * ((n : ℝ) ^ N0 * C_prod * C_tail) * localBound m n ‖w‖ := by
          gcongr
  have hloc_w_nn : 0 ≤ localBound m n ‖w‖ := by
    unfold localBound
    split_ifs
    · exact Real.rpow_nonneg hwp.le _
    · positivity
    · exact zero_le_one
  calc ‖𝓕 sR w‖
      ≤ ‖𝓕 sR₁ w‖ + ‖𝓕 sR₂ w‖ := by rw [hf_add]; exact norm_add_le _ _
    _ ≤ (Cs 0 * C_ball + ((4 * π ^ 2) ^ N0)⁻¹ * ((n : ℝ) ^ N0 * C_prod * C_tail)) *
          localBound m n ‖w‖ := by
        linarith [hB_one, hB_two]
    _ ≤ K_core * localBound m n ‖w‖ := by gcongr; dsimp only [K_core]; linarith
    _ ≤ K_core * (C_sc * localBound m n ‖x‖) := by
        rw [hwx]; gcongr; exact hloc_sc ‖x‖ (norm_pos_iff.mpr hx) hx1
    _ = K_core * C_sc * localBound m n ‖x‖ := by ring

/-- Schwartz test pairing: `∫ x, kernel P lam x * φ x = ∫ ξ, s ξ * positiveFourierTest φ ξ`. -/
private lemma kernel_schwartz_pairing {n : ℕ} (hn : 0 < n) {P : MvPolynomial (Fin n) ℝ}
    (hP : StronglyElliptic P) {lam : ℝ} (hlam : lam ≠ 0) (φ : 𝓢(Space n, ℂ)) :
    (∫ x : Space n, kernel P lam x * φ x ∂volume) =
      ∫ ξ : Space n, resolventSymbol P lam ξ * positiveFourierTest φ ξ ∂volume := by
  let m := P.totalDegree
  let N0 : ℕ := n + 1
  let s := resolventSymbol P lam
  have hs_sm : ContDiff ℝ ∞ s := resolventSymbol_contDiff hP hlam
  -- Relate positiveFourierTest φ ξ to 𝓕 φ (scaleCLM n ξ)
  have hpos_eq : ∀ ξ : Space n, positiveFourierTest φ ξ = 𝓕 (φ : Space n → ℂ) (scaleCLM n ξ) := by
    intro ξ
    simp only [positiveFourierTest, Real.fourier_eq', scaleCLM_apply, inner_smul_right,
      smul_eq_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    congr 1
    congr 1
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    push_cast
    field_simp
  -- Define sequence of cutoff approximants R_j = (j : ℝ) + 1
  let Rseq : ℕ → ℝ := fun j => (j : ℝ) + 1
  have hR_ge : ∀ j : ℕ, 1 ≤ Rseq j := fun j => by dsimp only [Rseq]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hR_pos : ∀ j : ℕ, 0 < Rseq j := fun j => lt_of_lt_of_le zero_lt_one (hR_ge j)
  let sSeq : ℕ → Space n → ℂ := fun j ξ => cutoff (Rseq j) ξ * s ξ
  let KSeq : ℕ → Space n → ℂ := fun j x => 𝓕 (sSeq j) (scaleCLM n x)
  -- Step 1: Fubini for each j using VectorFourier.integral_bilin_fourierIntegral_eq_flip
  let Lpos : Space n →L[ℝ] Space n →L[ℝ] ℝ := (-(1 / (2 * π)) : ℝ) • innerSL ℝ
  have hLpos_flip : Lpos.toLinearMap₁₂.flip = Lpos.toLinearMap₁₂ := by
    ext x y
    simp only [LinearMap.flip_apply, ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply,
      Lpos, ContinuousLinearMap.smul_apply, innerSL_apply_apply ℝ]
    rw [real_inner_comm]
  have hFubini : ∀ j : ℕ,
      (∫ x : Space n, KSeq j x * φ x ∂volume) =
        ∫ ξ : Space n, sSeq j ξ * positiveFourierTest φ ξ ∂volume := by
    intro j
    have hsj_int : Integrable (sSeq j) volume :=
      ((cutoff_contDiff (Rseq j)).mul hs_sm).continuous.integrable_of_hasCompactSupport
        ((cutoff_hasCompactSupport (hR_pos j)).mul_right)
    have hK_eq : ∀ x : Space n,
        KSeq j x = VectorFourier.fourierIntegral 𝐞 volume Lpos.toLinearMap₁₂ (sSeq j) x := by
      intro x
      simp only [KSeq, Real.fourier_eq, VectorFourier.fourierIntegral, Lpos, scaleCLM_apply,
        ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, ContinuousLinearMap.smul_apply,
        innerSL_apply_apply ℝ, inner_smul_right, smul_eq_mul]
    have hP_eq : ∀ ξ : Space n,
        positiveFourierTest φ ξ =
          VectorFourier.fourierIntegral 𝐞 volume Lpos.toLinearMap₁₂.flip (φ : Space n → ℂ) ξ := by
      intro ξ
      rw [hLpos_flip, hpos_eq ξ]
      simp only [Real.fourier_eq, VectorFourier.fourierIntegral, Lpos, scaleCLM_apply,
        ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, ContinuousLinearMap.smul_apply,
        innerSL_apply_apply ℝ, inner_smul_right, smul_eq_mul]
    simp_rw [hK_eq, hP_eq]
    simpa [ContinuousLinearMap.mul_apply'] using
      VectorFourier.integral_bilin_fourierIntegral_eq_flip (ContinuousLinearMap.mul ℂ ℂ)
        (L := Lpos.toLinearMap₁₂) Real.continuous_fourierChar Lpos.continuous₂ hsj_int
        (φ.integrable (μ := volume))
  -- Step 2: RHS converges to `∫ ξ, s ξ * positiveFourierTest φ ξ` by DCT
  have hRHS : Tendsto (fun j => ∫ ξ : Space n, sSeq j ξ * positiveFourierTest φ ξ ∂volume)
      atTop (𝓝 (∫ ξ : Space n, s ξ * positiveFourierTest φ ξ ∂volume)) := by
    obtain ⟨C0, hC0_pos, hC0⟩ := norm_iteratedFDeriv_resolventSymbol_le hP hlam 0
    have hs_bd : ∀ ξ : Space n, ‖s ξ‖ ≤ C0 := by
      intro ξ
      have h1 := hC0 ξ
      simp only [norm_iteratedFDeriv_zero, add_zero] at h1
      exact h1.trans (mul_le_of_le_one_right hC0_pos.le
        (inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg ξ]))))
    have hfour_int : Integrable (fun ξ : Space n => positiveFourierTest φ ξ) volume := by
      simp_rw [hpos_eq]
      have hF : Integrable (𝓕 (φ : Space n → ℂ)) volume := by
        rw [← SchwartzMap.fourier_coe]
        exact (𝓕 φ).integrable
      exact hF.comp_smul (neg_ne_zero.mpr (by positivity))
    refine tendsto_integral_of_dominated_convergence
      (fun ξ : Space n => C0 * ‖positiveFourierTest φ ξ‖)
      (fun j => (((cutoff_contDiff (Rseq j)).mul hs_sm).continuous.mul
        (by
          show Continuous (fun ξ : Space n => positiveFourierTest φ ξ)
          simp_rw [hpos_eq]
          have hc : Continuous (𝓕 (φ : Space n → ℂ)) := by
            rw [← SchwartzMap.fourier_coe]; exact (𝓕 φ).continuous
          exact hc.comp (scaleCLM n).continuous)).aestronglyMeasurable)
      (hfour_int.norm.const_mul C0)
      (fun j => Eventually.of_forall fun ξ => ?_)
      (Eventually.of_forall fun ξ => ?_)
    · rw [norm_mul, norm_mul]
      calc ‖cutoff (Rseq j) ξ‖ * ‖s ξ‖ * ‖positiveFourierTest φ ξ‖
          ≤ 1 * C0 * ‖positiveFourierTest φ ξ‖ := by
            gcongr
            · exact norm_cutoff_le_one _ _
            · exact hs_bd ξ
        _ = C0 * ‖positiveFourierTest φ ξ‖ := by ring
    · refine tendsto_const_nhds.congr' ?_
      refine Filter.eventually_atTop.mpr ⟨Nat.ceil ‖ξ‖, fun j hj => ?_⟩
      have hle : ‖ξ‖ ≤ Rseq j := by
        dsimp only [Rseq]
        linarith [Nat.le_ceil ‖ξ‖, show (Nat.ceil ‖ξ‖ : ℝ) ≤ (j : ℝ) by exact_mod_cast hj]
      simp [sSeq, cutoff_eq_one (hR_pos j) hle]
  -- Step 3: LHS converges to `∫ x, kernel P lam x * φ x` by DCT
  have hLHS : Tendsto (fun j => ∫ x : Space n, KSeq j x * φ x ∂volume)
      atTop (𝓝 (∫ x : Space n, kernel P lam x * φ x ∂volume)) := by
    -- Uniform bound on `iterLaplacian N0 (sSeq j)` for pointwise convergence & outer region `‖x‖ ≥ 1`
    choose Cs hCs hCs_bd using fun r : ℕ => norm_iteratedFDeriv_resolventSymbol_le hP hlam r
    choose B0 hB0 hB0_bd using fun j : ℕ => norm_iteratedFDeriv_cutoff_le (n := n) j
    let C_cut : ℝ := ∑ i ∈ Finset.range (2 * N0 + 1),
      ((2 * N0).choose i : ℝ) * B0 i * Cs (2 * N0 - i)
    have hC_cut_nn : 0 ≤ C_cut :=
      Finset.sum_nonneg fun i _ => by have := hB0 i; have := hCs (2 * N0 - i); positivity
    have hlap_dom : ∀ j : ℕ, ∀ ξ : Space n,
        ‖iterLaplacian N0 (sSeq j) ξ‖ ≤
          (n : ℝ) ^ N0 * C_cut * ((1 + ‖ξ‖) ^ (m + 2 * N0))⁻¹ := by
      intro j ξ
      have h0 := norm_iteratedFDeriv_iterLaplacian_le N0
        ((cutoff_contDiff (Rseq j)).mul hs_sm) 0 ξ
      rw [norm_iteratedFDeriv_zero, norm_iteratedFDeriv_congr_order (Nat.zero_add (2 * N0))] at h0
      refine h0.trans ?_
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (norm_iteratedFDeriv_mul_decay (r := 2 * N0) (cutoff_contDiff (Rseq j)) hs_sm
          (fun i _ => (hB0 i).le) (fun i _ => (hCs i).le)
          (fun i _ η => hB0_bd i (Rseq j) (hR_ge j) η) (fun i _ η => hCs_bd i η) ξ)
        (by positivity)
    have h_int_dom : Integrable (fun ξ : Space n =>
        (n : ℝ) ^ N0 * C_cut * ((1 + ‖ξ‖) ^ (m + 2 * N0))⁻¹) volume :=
      (integrable_one_add_norm_pow (n := n) (r := m + 2 * N0) (by omega)).const_mul _
    -- Outer bound for `1 ≤ ‖x‖`: `‖KSeq j x‖ ≤ C_out` uniformly in j
    let I_dom : ℝ := ∫ ξ : Space n, (n : ℝ) ^ N0 * C_cut * ((1 + ‖ξ‖) ^ (m + 2 * N0))⁻¹ ∂volume
    have hI_dom_nn : 0 ≤ I_dom := integral_nonneg fun _ => by positivity
    let C_out : ℝ := I_dom + 1
    have hKSeq_lap : ∀ j : ℕ, ∀ x : Space n, x ≠ 0 →
        KSeq j x = lapSymbolInv N0 (scaleCLM n x) *
          𝓕 (iterLaplacian N0 (sSeq j)) (scaleCLM n x) := by
      intro j x hx
      have hsj_sm : ContDiff ℝ ∞ (sSeq j) := (cutoff_contDiff (Rseq j)).mul hs_sm
      have hsj_cs : HasCompactSupport (sSeq j) := (cutoff_hasCompactSupport (hR_pos j)).mul_right
      have hderiv_int : ∀ r ≤ 2 * N0, Integrable (iteratedFDeriv ℝ r (sSeq j)) volume :=
        fun r _ => (hsj_sm.continuous_iteratedFDeriv (natCast_le_infty r)).integrable_of_hasCompactSupport
          (hsj_cs.iteratedFDeriv r)
      dsimp only [KSeq]
      rw [fourier_iterLaplacian N0 hsj_sm hderiv_int (scaleCLM n x), ← mul_assoc]
      simp only [lapSymbolInv]
      rw [inv_mul_cancel₀ (lapSymbol_ne_zero N0 (scaleCLM_ne_zero hx)), one_mul]
    have hOuter : ∀ j : ℕ, ∀ x : Space n, 1 ≤ ‖x‖ → ‖KSeq j x‖ ≤ C_out := by
      intro j x hx1
      have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hx1)
      rw [hKSeq_lap j x hx0, norm_mul]
      have hwx : ‖scaleCLM n x‖ = (1 / (2 * π)) * ‖x‖ := by
        rw [scaleCLM_apply, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
      have hinv_le : ‖lapSymbolInv N0 (scaleCLM n x)‖ ≤ 1 := by
        simp only [lapSymbolInv, lapSymbol, norm_inv, norm_pow, norm_mul, norm_neg,
          Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
          Real.norm_of_nonneg Real.pi_pos.le, hwx]
        have hcalc : 4 * π ^ 2 * (1 / (2 * π) * ‖x‖) ^ 2 = ‖x‖ ^ 2 := by
          have hpi : π ≠ 0 := Real.pi_ne_zero
          field_simp
          ring
        rw [hcalc]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ hx1))
      have hfour_le : ‖𝓕 (iterLaplacian N0 (sSeq j)) (scaleCLM n x)‖ ≤ I_dom := by
        refine (VectorFourier.norm_fourierIntegral_le_integral_norm _ _ _ _ _).trans ?_
        have hl_int : Integrable (fun ξ => ‖iterLaplacian N0 (sSeq j) ξ‖) volume :=
          (h_int_dom.mono'
            ((contDiff_iterLaplacian N0 ((cutoff_contDiff (Rseq j)).mul hs_sm)).continuous.aestronglyMeasurable)
            (Eventually.of_forall (hlap_dom j))).norm
        exact integral_mono hl_int h_int_dom (hlap_dom j)
      calc ‖lapSymbolInv N0 (scaleCLM n x)‖ * ‖𝓕 (iterLaplacian N0 (sSeq j)) (scaleCLM n x)‖
          ≤ 1 * I_dom := mul_le_mul hinv_le hfour_le (norm_nonneg _) zero_le_one
        _ ≤ C_out := by dsimp only [C_out]; linarith
    -- Inner uniform bound for `x ≠ 0, ‖x‖ ≤ 1`
    obtain ⟨C_in, hC_in, hInner⟩ := kernelApprox_uniform_local_bound hn hP hlam
    -- Boundedness of φ on all of Space n
    obtain ⟨M_φ, _, hM_φ⟩ := φ.decay 0 0
    have hφ_bd : ∀ x : Space n, ‖φ x‖ ≤ max M_φ 0 := by
      intro x
      have h0 := hM_φ x
      simp only [pow_zero, one_mul, norm_iteratedFDeriv_zero] at h0
      exact h0.trans (le_max_left _ _)
    -- Combined integrable dominator on Space n
    let dom : Space n → ℝ := fun x =>
      if ‖x‖ ≤ 1 then C_in * max M_φ 0 * localBound m n ‖x‖ else C_out * ‖φ x‖
    have hdom_int : Integrable dom volume := by
      have h1 : IntegrableOn dom (Metric.closedBall 0 1) volume := by
        refine IntegrableOn.congr_fun
          ((integrableOn_localBound_closedBall hn hP.1).const_mul (C_in * max M_φ 0))
          (fun x hx => ?_) measurableSet_closedBall
        rw [mem_closedBall_zero_iff] at hx
        simp [dom, hx, m]
      have h2 : IntegrableOn dom (Metric.closedBall 0 1)ᶜ volume := by
        refine ((φ.integrable (μ := volume)).norm.const_mul C_out).integrableOn.congr_fun
          (fun x hx => ?_) measurableSet_closedBall.compl
        rw [mem_compl_iff, mem_closedBall_zero_iff] at hx
        simp [dom, hx]
      rw [← integrableOn_univ, ← union_compl_self (Metric.closedBall (0 : Space n) 1)]
      exact h1.union h2
    -- Pointwise convergence KSeq j x → kernel P lam x for all x ≠ 0
    have hpt_lim : ∀ x : Space n, x ≠ 0 →
        Tendsto (fun j => KSeq j x * φ x) atTop (𝓝 (kernel P lam x * φ x)) := by
      intro x hx
      have hlim_four : Tendsto (fun j => 𝓕 (iterLaplacian N0 (sSeq j)) (scaleCLM n x))
          atTop (𝓝 (𝓕 (iterLaplacian N0 s) (scaleCLM n x))) := by
        simp only [Real.fourier_eq]
        refine tendsto_integral_of_dominated_convergence
          (fun ξ : Space n => (n : ℝ) ^ N0 * C_cut * ((1 + ‖ξ‖) ^ (m + 2 * N0))⁻¹)
          (fun j => ((Real.continuous_fourierChar.comp (continuous_inner.comp
            (continuous_id.prodMk continuous_const) |>.neg)).smul
            (contDiff_iterLaplacian N0 ((cutoff_contDiff (Rseq j)).mul hs_sm)).continuous).aestronglyMeasurable)
          h_int_dom
          (fun j => Eventually.of_forall fun ξ => by
            rw [Circle.norm_smul]; exact hlap_dom j ξ)
          (Eventually.of_forall fun ξ => ?_)
        refine tendsto_const_nhds.congr' ?_
        refine Filter.eventually_atTop.mpr ⟨Nat.ceil ‖ξ‖ + 1, fun j hj => ?_⟩
        have hlt_ball : ξ ∈ Metric.ball (0 : Space n) (Rseq j) := by
          rw [Metric.mem_ball, dist_zero_right]
          dsimp only [Rseq]
          have : (Nat.ceil ‖ξ‖ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hj
          linarith [Nat.le_ceil ‖ξ‖]
        have heq_ball : EqOn (sSeq j) s (Metric.ball 0 (Rseq j)) := by
          intro η hη
          rw [Metric.mem_ball, dist_zero_right] at hη
          simp [sSeq, cutoff_eq_one (hR_pos j) hη.le]
        dsimp only
        rw [iterLaplacian_eq_of_eqOn_open N0 Metric.isOpen_ball heq_ball hlt_ball]
      have hK_eq : kernel P lam x =
          lapSymbolInv N0 (scaleCLM n x) * 𝓕 (iterLaplacian N0 s) (scaleCLM n x) := by
        change kernelCore P lam (scaleCLM n x) = _
        simp only [kernelCore, if_neg (scaleCLM_ne_zero hx), N0, s]
      have hlim_K : Tendsto (fun j => KSeq j x) atTop (𝓝 (kernel P lam x)) := by
        rw [hK_eq]
        have hcongr : (fun j => KSeq j x) =
            fun j => lapSymbolInv N0 (scaleCLM n x) *
              𝓕 (iterLaplacian N0 (sSeq j)) (scaleCLM n x) :=
          funext fun j => hKSeq_lap j x hx
        rw [hcongr]
        exact tendsto_const_nhds.mul hlim_four
      exact hlim_K.mul tendsto_const_nhds
    have h0ae : ∀ᵐ x : Space n ∂volume, x ≠ 0 := by
      rw [ae_iff]
      simpa using measure_singleton_zero hn
    refine tendsto_integral_of_dominated_convergence dom
      (fun j => ?_) hdom_int
      (fun j => by
        filter_upwards [h0ae] with x hx
        rw [norm_mul]
        dsimp only [dom]
        split_ifs with hx1
        · calc ‖KSeq j x‖ * ‖φ x‖
              ≤ (C_in * localBound m n ‖x‖) * max M_φ 0 :=
                mul_le_mul (hInner (Rseq j) (hR_ge j) x hx hx1) (hφ_bd x) (norm_nonneg _)
                  (by
                    have hwp : 0 < ‖x‖ := norm_pos_iff.mpr hx
                    have hlb : 0 ≤ localBound m n ‖x‖ := by
                      unfold localBound; split_ifs
                      · exact Real.rpow_nonneg hwp.le _
                      · positivity
                      · exact zero_le_one
                    positivity)
            _ = C_in * max M_φ 0 * localBound m n ‖x‖ := by ring
        · push_neg at hx1
          exact mul_le_mul_of_nonneg_right (hOuter j x hx1.le) (norm_nonneg _))
      (by filter_upwards [h0ae] with x hx; exact hpt_lim x hx)
    -- Continuity / measurability of KSeq j * φ
    have hsj_int : Integrable (sSeq j) volume :=
      ((cutoff_contDiff (Rseq j)).mul hs_sm).continuous.integrable_of_hasCompactSupport
        ((cutoff_hasCompactSupport (hR_pos j)).mul_right)
    have hK_cont : Continuous (KSeq j) :=
      (VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        continuous_inner hsj_int).comp (scaleCLM n).continuous
    exact (hK_cont.mul φ.continuous).aestronglyMeasurable
  have hLHS' : Tendsto (fun j => ∫ ξ : Space n, sSeq j ξ * positiveFourierTest φ ξ ∂volume)
      atTop (𝓝 (∫ x : Space n, kernel P lam x * φ x ∂volume)) := by
    simpa only [hFubini] using hLHS
  exact tendsto_nhds_unique hLHS' hRHS

end

end OMA.P_mo_120278

theorem OMA.solution : type_of% @OMA.S_mo_120278.main := by
  intro n hn P hP lam hlam
  refine ⟨OMA.P_mo_120278.kernel P lam, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_120278.kernel_integrable hn hP hlam
  · exact OMA.P_mo_120278.kernel_contDiffOn hP hlam
  · exact OMA.P_mo_120278.kernel_schwartz_pairing hn hP hlam
  · exact OMA.P_mo_120278.kernel_local_bound hn hP hlam
  · exact OMA.P_mo_120278.kernel_rapid_decay hP hlam
  · exact fun k hk => OMA.P_mo_120278.kernel_contDiff_of_lt hP hlam hk

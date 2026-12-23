import OMAStatements.S_mo_369940
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

namespace MO369940

open MeasureTheory Set Filter Metric
open scoped ContDiff ENNReal NNReal Topology BigOperators InnerProductSpace
open OMA.S_mo_369940

noncomputable section

/-! ### Module 1: Geometry, scaling, dyadic shell integrals, coordinate IBP, and Lebesgue differentiation -/

private lemma finrank_point (d : ℕ) : Module.finrank ℝ (Point d) = d := by
  simp [Point]

private lemma nontrivial_point {d : ℕ} (hd : 1 ≤ d) : Nontrivial (Point d) := by
  refine ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ), 0, fun h => ?_⟩⟩
  have := congrArg norm h
  simp at this

private lemma measurableSet_unitBall (d : ℕ) : MeasurableSet (unitBall d) :=
  isOpen_ball.measurableSet

private lemma measurableSet_innerBall (d : ℕ) : MeasurableSet (innerBall d) :=
  isOpen_ball.measurableSet

private lemma vol_unitBall_pos {d : ℕ} : 0 < (volume : Measure (Point d)).real (unitBall d) := by
  rw [Measure.real, unitBall]
  exact ENNReal.toReal_pos (measure_ball_pos volume (0 : Point d) zero_lt_one).ne' measure_ball_lt_top.ne

/-- Change of variables under positive scaling `x ↦ r • x` on `Point d`. -/
private lemma integral_smul_set {d : ℕ} {r : ℝ} (hr : 0 < r) {s : Set (Point d)}
    (hs : MeasurableSet s) (f : Point d → ℝ) :
    (∫ x in ((r • ·) '' s), f x) = r ^ d * ∫ y in s, f (r • y) := by
  have hderiv : ∀ y ∈ s, HasFDerivWithinAt (fun z : Point d => r • z)
      (r • ContinuousLinearMap.id ℝ (Point d)) s y := fun y _ =>
    ((hasFDerivAt_id y).const_smul r).hasFDerivWithinAt
  have hinj : InjOn (fun z : Point d => r • z) s := fun _ _ _ _ h =>
    smul_right_injective (Point d) hr.ne' h
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs hderiv hinj, ← integral_const_mul]
  refine setIntegral_congr_fun hs fun y _ => ?_
  have hdet : |(r • ContinuousLinearMap.id ℝ (Point d)).det| = r ^ d := by
    change |LinearMap.det (r • LinearMap.id)| = r ^ d
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_point, abs_of_pos (pow_pos hr d)]
  rw [smul_eq_mul, hdet]

private lemma lintegral_smul_set {d : ℕ} {r : ℝ} (hr : 0 < r) {s : Set (Point d)}
    (hs : MeasurableSet s) {f : Point d → ℝ≥0∞} (hf : AEMeasurable (fun y => f (r • y)) (volume.restrict s)) :
    (∫⁻ x in ((r • ·) '' s), f x) = ENNReal.ofReal (r ^ d) * ∫⁻ y in s, f (r • y) := by
  have hderiv : ∀ y ∈ s, HasFDerivWithinAt (fun z : Point d => r • z)
      (r • ContinuousLinearMap.id ℝ (Point d)) s y := fun y _ =>
    ((hasFDerivAt_id y).const_smul r).hasFDerivWithinAt
  have hinj : InjOn (fun z : Point d => r • z) s := fun _ _ _ _ h =>
    smul_right_injective (Point d) hr.ne' h
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hderiv hinj,
    ← lintegral_const_mul'' _ hf]
  refine setLIntegral_congr_fun hs (fun y _ => ?_)
  have hdet : |(r • ContinuousLinearMap.id ℝ (Point d)).det| = r ^ d := by
    change |LinearMap.det (r • LinearMap.id)| = r ^ d
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_point, abs_of_pos (pow_pos hr d)]
  rw [hdet]

private lemma image_smul_ball {d : ℕ} {r R : ℝ} (hr : 0 < r) :
    (r • ·) '' ball (0 : Point d) R = ball (0 : Point d) (r * R) := by
  ext x; constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hr.le] at hy ⊢
    exact mul_lt_mul_of_pos_left hy hr
  · intro hx
    refine ⟨r⁻¹ • x, ?_, by change r • r⁻¹ • x = x; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]⟩
    simp only [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)] at hx ⊢
    rw [inv_mul_lt_iff₀ hr]; exact hx

private lemma volume_ball_eq {d : ℕ} {R : ℝ} (hR : 0 < R) :
    (volume : Measure (Point d)) (ball (0 : Point d) R) =
      ENNReal.ofReal (R ^ d) * (volume : Measure (Point d)) (unitBall d) := by
  have h1 : ball (0 : Point d) R = (R • ·) '' unitBall d := by
    rw [unitBall, image_smul_ball hR, mul_one]
  rw [h1]
  have h2 := lintegral_smul_set hR (measurableSet_unitBall d) (f := fun _ => (1 : ℝ≥0∞)) aemeasurable_const
  simp only [setLIntegral_one] at h2
  exact h2

/-- Dyadic shell proof: `‖x‖ ^ (α - d)` is integrable on `ball 0 R` for all `α > 0`, `R > 0`, `d ≥ 1`. -/
private lemma integrableOn_norm_rpow_ball {d : ℕ} {α R : ℝ} (hd : 1 ≤ d) (hα : 0 < α) (hR : 0 < R) :
    IntegrableOn (fun x : Point d => ‖x‖ ^ (α - (d : ℝ))) (ball (0 : Point d) R) volume := by
  have : Nontrivial (Point d) := nontrivial_point hd
  refine ⟨(continuous_norm.measurable.pow_const _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => Real.rpow_nonneg (norm_nonneg x) _)]
  have h0 : (volume : Measure (Point d)) {(0 : Point d)} = 0 := measure_singleton 0
  let A : ℕ → Set (Point d) := fun k =>
    closedBall (0 : Point d) (R * (2 : ℝ) ^ (-(k : ℤ))) \
      closedBall (0 : Point d) (R * (2 : ℝ) ^ (-((k : ℤ) + 1)))
  have hsub : ball (0 : Point d) R \ {(0 : Point d)} ⊆ ⋃ k : ℕ, A k := fun x ⟨hx, hx0⟩ => by
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hlt : ‖x‖ < R := by simpa [mem_ball] using hx
    have hq : 1 < R / ‖x‖ := (one_lt_div hnx).mpr hlt
    have hex : ∃ n : ℕ, R / ‖x‖ < (2 : ℝ) ^ (n + 1) := by
      obtain ⟨n, hn⟩ := exists_nat_gt (R / ‖x‖)
      refine ⟨n, lt_of_lt_of_le hn ?_⟩
      have hnat : n ≤ 2 ^ (n + 1) := le_trans (Nat.le_succ n) (Nat.lt_two_pow_self (n := n + 1)).le
      exact_mod_cast hnat
    classical
    let k := Nat.find hex
    have hk_spec : R / ‖x‖ < (2 : ℝ) ^ (k + 1) := Nat.find_spec hex
    have hk_min : (2 : ℝ) ^ k ≤ R / ‖x‖ := by
      by_cases hk0 : k = 0
      · rw [hk0, pow_zero]; exact hq.le
      · have hprev := Nat.find_min hex (show k - 1 < k by omega)
        push Not at hprev
        rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at hprev
    refine mem_iUnion.mpr ⟨k, ?_⟩
    simp only [A, Set.mem_sdiff, mem_closedBall, dist_zero_right, not_le]
    refine ⟨?_, ?_⟩
    · rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ hnx).mp hk_min; linarith
    · rw [zpow_neg, show ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
        ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
      have := (div_lt_iff₀ hnx).mp hk_spec; linarith
  have hAe : (∫⁻ x in ball (0 : Point d) R, ENNReal.ofReal (‖x‖ ^ (α - (d : ℝ)))) =
      ∫⁻ x in ball (0 : Point d) R \ {(0 : Point d)}, ENNReal.ofReal (‖x‖ ^ (α - (d : ℝ))) := by
    refine setLIntegral_congr ?_
    have hdiff : ((ball (0 : Point d) R \ {(0 : Point d)} : Set (Point d)) : Set (Point d)) =ᵐ[volume]
        ball (0 : Point d) R := by
      rw [ae_eq_set]
      constructor
      · refine measure_mono_null (fun x hx => ?_) (measure_empty (μ := volume))
        exact False.elim (hx.2 hx.1.1)
      · refine measure_mono_null (fun x hx => ?_) h0
        by_contra hx0
        exact hx.2 ⟨hx.1, hx0⟩
    exact hdiff.symm
  rw [hAe]
  have hshell : ∀ k : ℕ,
      (∫⁻ x in A k, ENNReal.ofReal (‖x‖ ^ (α - (d : ℝ)))) ≤
        ENNReal.ofReal (R ^ α * (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (-(α * (k : ℝ)))) *
          (volume : Measure (Point d)) (ball (0 : Point d) 2) := fun k => by
    set r : ℝ := R * (2 : ℝ) ^ (-(k : ℤ))
    have hr : 0 < r := by dsimp [r]; positivity
    have hhalf : R * (2 : ℝ) ^ (-((k : ℤ) + 1)) = r / 2 := by
      dsimp [r]; rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]; ring
    have hA_sub : A k ⊆ ball (0 : Point d) (2 * r) := fun x hx => by
      simp only [A, Set.mem_sdiff, mem_closedBall, dist_zero_right] at hx
      simp only [mem_ball, dist_zero_right]; linarith [hx.1]
    have hpt : ∀ x ∈ A k, ‖x‖ ^ (α - (d : ℝ)) ≤ (r / 2) ^ (α - (d : ℝ)) ∨
        ‖x‖ ^ (α - (d : ℝ)) ≤ r ^ (α - (d : ℝ)) := fun x hx => by
      simp only [A, Set.mem_sdiff, mem_closedBall, dist_zero_right, not_le] at hx
      have hlow : r / 2 < ‖x‖ := by have h2 := hx.2; rwa [hhalf] at h2
      by_cases hsign : 0 ≤ α - (d : ℝ)
      · right; exact Real.rpow_le_rpow (norm_nonneg x) hx.1 hsign
      · left; exact Real.rpow_le_rpow_of_nonpos (half_pos hr) hlow.le (le_of_not_ge hsign)
    have hbound_c : ∀ x ∈ A k, ‖x‖ ^ (α - (d : ℝ)) ≤
        max ((r / 2) ^ (α - (d : ℝ))) (r ^ (α - (d : ℝ))) := fun x hx => by
      rcases hpt x hx with h | h
      · exact h.trans (le_max_left _ _)
      · exact h.trans (le_max_right _ _)
    have hmax_le : max ((r / 2) ^ (α - (d : ℝ))) (r ^ (α - (d : ℝ))) ≤
        (2 : ℝ) ^ (d : ℝ) * r ^ (α - (d : ℝ)) := by
      apply max_le
      · rw [div_eq_mul_inv, Real.mul_rpow hr.le (by positivity), mul_comm]
        gcongr
        rw [Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num), neg_sub]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      · calc r ^ (α - (d : ℝ)) = 1 * r ^ (α - (d : ℝ)) := (one_mul _).symm
          _ ≤ (2 : ℝ) ^ (d : ℝ) * r ^ (α - (d : ℝ)) := by
            gcongr; exact Real.one_le_rpow (by norm_num) (Nat.cast_nonneg d)
    have hvol_le : (volume : Measure (Point d)) (A k) ≤
        ENNReal.ofReal (r ^ d) * (volume : Measure (Point d)) (ball (0 : Point d) 2) := by
      calc (volume : Measure (Point d)) (A k)
          ≤ (volume : Measure (Point d)) (ball (0 : Point d) (2 * r)) := measure_mono hA_sub
        _ = ENNReal.ofReal ((2 * r) ^ d) * (volume : Measure (Point d)) (unitBall d) :=
            volume_ball_eq (by positivity)
        _ = ENNReal.ofReal (r ^ d) * (ENNReal.ofReal ((2 : ℝ) ^ d) * (volume : Measure (Point d)) (unitBall d)) := by
            rw [mul_pow, mul_comm ((2 : ℝ) ^ d), ENNReal.ofReal_mul (by positivity), mul_assoc]
        _ = ENNReal.ofReal (r ^ d) * (volume : Measure (Point d)) (ball (0 : Point d) 2) := by
            rw [← volume_ball_eq (by norm_num : (0 : ℝ) < 2)]
    calc (∫⁻ x in A k, ENNReal.ofReal (‖x‖ ^ (α - (d : ℝ))))
        ≤ ∫⁻ _ in A k, ENNReal.ofReal ((2 : ℝ) ^ (d : ℝ) * r ^ (α - (d : ℝ))) :=
          setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun x hx =>
            ENNReal.ofReal_le_ofReal ((hbound_c x hx).trans hmax_le))
      _ = ENNReal.ofReal ((2 : ℝ) ^ (d : ℝ) * r ^ (α - (d : ℝ))) * (volume : Measure (Point d)) (A k) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (d : ℝ) * r ^ (α - (d : ℝ))) *
            (ENNReal.ofReal (r ^ d) * (volume : Measure (Point d)) (ball (0 : Point d) 2)) := by
          gcongr
      _ = ENNReal.ofReal (R ^ α * (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (-(α * (k : ℝ)))) *
            (volume : Measure (Point d)) (ball (0 : Point d) 2) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          have hrpow : r ^ (α - (d : ℝ)) * r ^ d = r ^ α := by
            rw [← Real.rpow_natCast r d, ← Real.rpow_add hr, sub_add_cancel]
          have hrα : r ^ α = R ^ α * (2 : ℝ) ^ (-(α * (k : ℝ))) := by
            dsimp [r]
            rw [Real.mul_rpow hR.le (by positivity), ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num)]
            congr 2; push_cast; ring
          calc (2 : ℝ) ^ (d : ℝ) * r ^ (α - (d : ℝ)) * r ^ d
              = (2 : ℝ) ^ (d : ℝ) * (r ^ (α - (d : ℝ)) * r ^ d) := by ring
            _ = (2 : ℝ) ^ (d : ℝ) * r ^ α := by rw [hrpow]
            _ = R ^ α * (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (-(α * (k : ℝ))) := by rw [hrα]; ring
  have hsum_lt : (∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(α * (k : ℝ))))) < ⊤ := by
    have hq_lt : (2 : ℝ) ^ (-α) < 1 := by
      rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by simp]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
    have hq_nn : 0 ≤ (2 : ℝ) ^ (-α) := by positivity
    have heq : (fun k : ℕ => ENNReal.ofReal ((2 : ℝ) ^ (-(α * (k : ℝ))))) =
        fun k : ℕ => (ENNReal.ofReal ((2 : ℝ) ^ (-α))) ^ k := by
      ext k
      rw [← ENNReal.ofReal_pow hq_nn, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 2; ring
    rw [heq, ENNReal.tsum_geometric]
    exact ENNReal.inv_lt_top.mpr (tsub_pos_of_lt (by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hq_lt))
  calc (∫⁻ x in ball (0 : Point d) R \ {(0 : Point d)}, ENNReal.ofReal (‖x‖ ^ (α - (d : ℝ))))
      ≤ ∫⁻ x in ⋃ k : ℕ, A k, ENNReal.ofReal (‖x‖ ^ (α - (d : ℝ))) := lintegral_mono_set hsub
    _ ≤ ∑' k : ℕ, ∫⁻ x in A k, ENNReal.ofReal (‖x‖ ^ (α - (d : ℝ))) := lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (R ^ α * (2 : ℝ) ^ (d : ℝ) * (2 : ℝ) ^ (-(α * (k : ℝ)))) *
          (volume : Measure (Point d)) (ball (0 : Point d) 2) := ENNReal.tsum_le_tsum hshell
    _ = ENNReal.ofReal (R ^ α * (2 : ℝ) ^ (d : ℝ)) *
          (volume : Measure (Point d)) (ball (0 : Point d) 2) *
          ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (-(α * (k : ℝ)))) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun k => ?_
        rw [ENNReal.ofReal_mul (by positivity)]; ring
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top) hsum_lt

/-- Dyadic exterior shell proof: `(‖z‖^2 + 1) ^ (-β / 2)` is integrable on `Point d` whenever `d < β`. -/
private lemma integrable_rpow_norm_sq_add_one {d : ℕ} {β : ℝ} (hβ : (d : ℝ) < β) :
    Integrable (fun z : Point d => (‖z‖ ^ 2 + 1) ^ (-β / 2)) volume := by
  have hβ_pos : 0 < β := lt_of_le_of_lt (Nat.cast_nonneg d) hβ
  have hcont : Continuous (fun z : Point d => (‖z‖ ^ 2 + 1) ^ (-β / 2)) :=
    ((continuous_norm.pow 2).add continuous_const).rpow_const fun z =>
      Or.inl (ne_of_gt (by show 0 < ‖z‖ ^ 2 + 1; linarith [sq_nonneg ‖z‖]))
  refine ⟨hcont.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => Real.rpow_nonneg (by positivity) _)]
  let B : ℕ → Set (Point d) := fun k =>
    ball (0 : Point d) ((2 : ℝ) ^ (k + 1)) \ ball (0 : Point d) ((2 : ℝ) ^ k)
  have huniv : (univ : Set (Point d)) ⊆ unitBall d ∪ ⋃ k : ℕ, B k := fun z _ => by
    by_cases hz : ‖z‖ < 1
    · exact Or.inl (by simpa [unitBall, mem_ball] using hz)
    · right
      push Not at hz
      have hex : ∃ n : ℕ, ‖z‖ < (2 : ℝ) ^ (n + 1) := by
        obtain ⟨n, hn⟩ := exists_nat_gt ‖z‖
        refine ⟨n, lt_of_lt_of_le hn ?_⟩
        have hnat : n ≤ 2 ^ (n + 1) := le_trans (Nat.le_succ n) (Nat.lt_two_pow_self (n := n + 1)).le
        exact_mod_cast hnat
      classical
      let k := Nat.find hex
      have hk_spec : ‖z‖ < (2 : ℝ) ^ (k + 1) := Nat.find_spec hex
      have hk_min : (2 : ℝ) ^ k ≤ ‖z‖ := by
        by_cases hk0 : k = 0
        · rw [hk0, pow_zero]; exact hz
        · have hprev := Nat.find_min hex (show k - 1 < k by omega)
          push Not at hprev
          rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at hprev
      exact mem_iUnion.mpr ⟨k, by simpa [B, Set.mem_sdiff, mem_ball] using ⟨hk_spec, hk_min⟩⟩
  have hball_lt : (∫⁻ z in unitBall d, ENNReal.ofReal ((‖z‖ ^ 2 + 1) ^ (-β / 2))) < ⊤ := by
    calc (∫⁻ z in unitBall d, ENNReal.ofReal ((‖z‖ ^ 2 + 1) ^ (-β / 2)))
        ≤ ∫⁻ _ in unitBall d, (1 : ℝ≥0∞) := by
          refine setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun z _ => ?_)
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos
            (by nlinarith [sq_nonneg ‖z‖]) (by linarith))
      _ = (volume : Measure (Point d)) (unitBall d) := setLIntegral_one _
      _ < ⊤ := measure_ball_lt_top
  have hshell : ∀ k : ℕ,
      (∫⁻ z in B k, ENNReal.ofReal ((‖z‖ ^ 2 + 1) ^ (-β / 2))) ≤
        ENNReal.ofReal ((2 : ℝ) ^ d * ((2 : ℝ) ^ ((d : ℝ) - β)) ^ k) *
          (volume : Measure (Point d)) (unitBall d) := fun k => by
    have hpt : ∀ z ∈ B k, (‖z‖ ^ 2 + 1) ^ (-β / 2) ≤ (2 : ℝ) ^ (-(β * (k : ℝ))) := fun z hz => by
      have hz_ge : (2 : ℝ) ^ k ≤ ‖z‖ := by simpa [B, Set.mem_sdiff, mem_ball] using hz.2
      have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ ‖z‖ ^ 2 + 1 := by
        have h1 : ((2 : ℝ) ^ k) ^ 2 ≤ ‖z‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) hz_ge 2
        linarith
      calc (‖z‖ ^ 2 + 1) ^ (-β / 2)
          ≤ (((2 : ℝ) ^ k) ^ 2) ^ (-β / 2) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by linarith)
        _ = (2 : ℝ) ^ (-(β * (k : ℝ))) := by
            rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
            congr 1; push_cast; ring
    calc (∫⁻ z in B k, ENNReal.ofReal ((‖z‖ ^ 2 + 1) ^ (-β / 2)))
        ≤ ∫⁻ _ in B k, ENNReal.ofReal ((2 : ℝ) ^ (-(β * (k : ℝ)))) :=
          setLIntegral_mono_ae (by fun_prop) (ae_of_all _ fun z hz =>
            ENNReal.ofReal_le_ofReal (hpt z hz))
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-(β * (k : ℝ)))) * (volume : Measure (Point d)) (B k) :=
          setLIntegral_const _ _
      _ ≤ ENNReal.ofReal ((2 : ℝ) ^ (-(β * (k : ℝ)))) *
            (volume : Measure (Point d)) (ball (0 : Point d) ((2 : ℝ) ^ (k + 1))) := by
          gcongr; exact sdiff_subset
      _ = ENNReal.ofReal ((2 : ℝ) ^ (-(β * (k : ℝ)))) *
            (ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ d) * (volume : Measure (Point d)) (unitBall d)) := by
          rw [volume_ball_eq (by positivity)]
      _ = ENNReal.ofReal ((2 : ℝ) ^ d * ((2 : ℝ) ^ ((d : ℝ) - β)) ^ k) *
            (volume : Measure (Point d)) (unitBall d) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          rw [← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) - β)) k, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast (2 : ℝ) d, ← Real.rpow_add (by norm_num),
            ← pow_mul, ← Real.rpow_natCast (2 : ℝ) ((k + 1) * d), ← Real.rpow_add (by norm_num)]
          congr 1; push_cast; ring
  have hsum_lt : (∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) - β))) ^ k) < ⊤ := by
    rw [ENNReal.tsum_geometric]
    refine ENNReal.inv_lt_top.mpr (tsub_pos_of_lt ?_)
    rw [← ENNReal.ofReal_one]
    refine (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ?_
    rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) by simp]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hext_lt : (∫⁻ z in ⋃ k : ℕ, B k, ENNReal.ofReal ((‖z‖ ^ 2 + 1) ^ (-β / 2))) < ⊤ := by
    calc (∫⁻ z in ⋃ k : ℕ, B k, ENNReal.ofReal ((‖z‖ ^ 2 + 1) ^ (-β / 2)))
        ≤ ∑' k : ℕ, ∫⁻ z in B k, ENNReal.ofReal ((‖z‖ ^ 2 + 1) ^ (-β / 2)) := lintegral_iUnion_le _ _
      _ ≤ ∑' k : ℕ, ENNReal.ofReal ((2 : ℝ) ^ d * ((2 : ℝ) ^ ((d : ℝ) - β)) ^ k) *
            (volume : Measure (Point d)) (unitBall d) := ENNReal.tsum_le_tsum hshell
      _ = ENNReal.ofReal ((2 : ℝ) ^ d) * (volume : Measure (Point d)) (unitBall d) *
            ∑' k : ℕ, (ENNReal.ofReal ((2 : ℝ) ^ ((d : ℝ) - β))) ^ k := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun k => ?_
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_pow (by positivity)]
          ring
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top) hsum_lt
  calc (∫⁻ z : Point d, ENNReal.ofReal ((‖z‖ ^ 2 + 1) ^ (-β / 2)))
      = ∫⁻ z in (univ : Set (Point d)), ENNReal.ofReal ((‖z‖ ^ 2 + 1) ^ (-β / 2)) := by
        rw [Measure.restrict_univ]
    _ ≤ ∫⁻ z in unitBall d ∪ ⋃ k : ℕ, B k, ENNReal.ofReal ((‖z‖ ^ 2 + 1) ^ (-β / 2)) :=
        lintegral_mono_set huniv
    _ ≤ (∫⁻ z in unitBall d, ENNReal.ofReal ((‖z‖ ^ 2 + 1) ^ (-β / 2))) +
          ∫⁻ z in ⋃ k : ℕ, B k, ENNReal.ofReal ((‖z‖ ^ 2 + 1) ^ (-β / 2)) :=
        lintegral_union_le _ _ _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hball_lt, hext_lt⟩

/-- Scaling identity for `∫ x in ball 0 R, ‖x‖ ^ (α - d)`. -/
private lemma integral_norm_rpow_ball_scale {d : ℕ} {α R : ℝ} (hR : 0 < R) :
    (∫ x in ball (0 : Point d) R, ‖x‖ ^ (α - (d : ℝ))) =
      R ^ α * ∫ y in unitBall d, ‖y‖ ^ (α - (d : ℝ)) := by
  have h1 : ball (0 : Point d) R = (R • ·) '' unitBall d := by
    rw [unitBall, image_smul_ball hR, mul_one]
  rw [h1, integral_smul_set hR (measurableSet_unitBall d)]
  have heq : (∫ y in unitBall d, ‖R • y‖ ^ (α - (d : ℝ))) =
      R ^ (α - (d : ℝ)) * ∫ y in unitBall d, ‖y‖ ^ (α - (d : ℝ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_unitBall d) fun y _ => ?_
    rw [norm_smul, Real.norm_of_nonneg hR.le, Real.mul_rpow hR.le (norm_nonneg y)]
  rw [heq, ← mul_assoc, ← Real.rpow_natCast R d, ← Real.rpow_add hR, add_sub_cancel]

/-- Dyadic lower bound for the critical `‖x‖ ^ (-d)` integral on an annulus. -/
private lemma lintegral_annulus_crit_ge {d : ℕ} (hd : 1 ≤ d) (N : ℕ) :
    ENNReal.ofReal ((N : ℝ) * (1 - (2 : ℝ) ^ (-(d : ℤ))) * (volume : Measure (Point d)).real (unitBall d)) ≤
      ∫⁻ x in ball (0 : Point d) (1 / 4) \ ball (0 : Point d) (1 / 4 * (2 : ℝ) ^ (-(N : ℤ))),
        ENNReal.ofReal (‖x‖ ^ (-(d : ℝ))) := by
  let S : ℕ → Set (Point d) := fun k =>
    ball (0 : Point d) (1 / 4 * (2 : ℝ) ^ (-(k : ℤ))) \
      ball (0 : Point d) (1 / 4 * (2 : ℝ) ^ (-((k : ℤ) + 1)))
  have hS_meas : ∀ k : ℕ, MeasurableSet (S k) := fun k =>
    isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
  have hdisj : Pairwise (Function.onFun Disjoint fun k : ℕ => S k) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    refine disjoint_left.mpr fun x hxi hxj => ?_
    have h1 : 1 / 4 * (2 : ℝ) ^ (-((i : ℤ) + 1)) ≤ ‖x‖ := by simpa [S, Set.mem_sdiff, mem_ball] using hxi.2
    have h2 : ‖x‖ < 1 / 4 * (2 : ℝ) ^ (-(j : ℤ)) := by simpa [S, Set.mem_sdiff, mem_ball] using hxj.1
    have hpow : (2 : ℝ) ^ (-(j : ℤ)) ≤ (2 : ℝ) ^ (-((i : ℤ) + 1)) := by
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hsub : (⋃ k ∈ Finset.range N, S k) ⊆
      ball (0 : Point d) (1 / 4) \ ball (0 : Point d) (1 / 4 * (2 : ℝ) ^ (-(N : ℤ))) := by
    intro x hx
    simp only [mem_iUnion, Finset.mem_range] at hx
    obtain ⟨k, hkN, hxk⟩ := hx
    have h1 : ‖x‖ < 1 / 4 * (2 : ℝ) ^ (-(k : ℤ)) := by simpa [S, Set.mem_sdiff, mem_ball] using hxk.1
    have h2 : 1 / 4 * (2 : ℝ) ^ (-((k : ℤ) + 1)) ≤ ‖x‖ := by simpa [S, Set.mem_sdiff, mem_ball] using hxk.2
    have hp1 : (2 : ℝ) ^ (-(k : ℤ)) ≤ 1 := by
      rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) by simp]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hp2 : (2 : ℝ) ^ (-(N : ℤ)) ≤ (2 : ℝ) ^ (-((k : ℤ) + 1)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    simp only [Set.mem_sdiff, mem_ball, dist_zero_right, not_lt]
    exact ⟨by linarith, by linarith⟩
  have hshell_ge : ∀ k : ℕ,
      ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(d : ℤ))) * (volume : Measure (Point d)).real (unitBall d)) ≤
        ∫⁻ x in S k, ENNReal.ofReal (‖x‖ ^ (-(d : ℝ))) := fun k => by
    set r : ℝ := 1 / 4 * (2 : ℝ) ^ (-(k : ℤ))
    have hr : 0 < r := by dsimp [r]; positivity
    have hhalf : 1 / 4 * (2 : ℝ) ^ (-((k : ℤ) + 1)) = r / 2 := by
      dsimp [r]; rw [neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one]; ring
    have hvol : (volume : Measure (Point d)) (S k) =
        ENNReal.ofReal (r ^ d * (1 - (2 : ℝ) ^ (-(d : ℤ)))) * (volume : Measure (Point d)) (unitBall d) := by
      have hsub_b : ball (0 : Point d) (r / 2) ⊆ ball (0 : Point d) r :=
        ball_subset_ball (by linarith)
      have hS_eq : S k = ball (0 : Point d) r \ ball (0 : Point d) (r / 2) := by
        dsimp [S]; rw [hhalf]
      have hvol_fin : (volume : Measure (Point d)) (unitBall d) ≠ ⊤ := measure_ball_lt_top.ne
      rw [hS_eq, measure_sdiff hsub_b isOpen_ball.measurableSet.nullMeasurableSet measure_ball_lt_top.ne,
        volume_ball_eq hr, volume_ball_eq (half_pos hr), ← ENNReal.sub_mul (fun _ _ => hvol_fin),
        ← ENNReal.ofReal_sub _ (by positivity)]
      congr 2
      rw [div_pow, zpow_neg, zpow_natCast]; ring
    have hpt : ∀ x ∈ S k, ENNReal.ofReal (r ^ (-(d : ℝ))) ≤ ENNReal.ofReal (‖x‖ ^ (-(d : ℝ))) := fun x hx => by
      apply ENNReal.ofReal_le_ofReal
      have hx_lt : ‖x‖ < r := by
        have h1 := hx.1
        simp only [mem_ball, dist_zero_right] at h1
        exact h1
      have hx_pos : 0 < ‖x‖ := lt_of_lt_of_le (half_pos hr) (by
        have h2 := hx.2
        simp only [mem_ball, dist_zero_right, not_lt] at h2
        rwa [hhalf] at h2)
      exact Real.rpow_le_rpow_of_nonpos hx_pos hx_lt.le (by linarith [Nat.cast_nonneg (α := ℝ) d])
    calc ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(d : ℤ))) * (volume : Measure (Point d)).real (unitBall d))
        = ENNReal.ofReal (r ^ (-(d : ℝ))) *
            (ENNReal.ofReal (r ^ d * (1 - (2 : ℝ) ^ (-(d : ℤ)))) * (volume : Measure (Point d)) (unitBall d)) := by
          have h1m : 0 ≤ 1 - (2 : ℝ) ^ (-(d : ℤ)) := by
            have : (2 : ℝ) ^ (-(d : ℤ)) ≤ 1 := by
              rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) by simp]
              exact zpow_le_zpow_right₀ (by norm_num) (by omega)
            linarith
          have hvol_ne : (volume : Measure (Point d)) (unitBall d) ≠ ⊤ := measure_ball_lt_top.ne
          rw [Measure.real, ENNReal.ofReal_mul h1m, ENNReal.ofReal_toReal hvol_ne,
            ← mul_assoc, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
          congr 2
          rw [← mul_assoc, ← Real.rpow_natCast r d, ← Real.rpow_add hr, neg_add_cancel, Real.rpow_zero, one_mul]
      _ = ∫⁻ _ in S k, ENNReal.ofReal (r ^ (-(d : ℝ))) := by
          rw [setLIntegral_const, hvol]
      _ ≤ ∫⁻ x in S k, ENNReal.ofReal (‖x‖ ^ (-(d : ℝ))) :=
          setLIntegral_mono_ae (Measurable.aemeasurable (by fun_prop)) (ae_of_all _ fun x hx => hpt x hx)
  calc ENNReal.ofReal ((N : ℝ) * (1 - (2 : ℝ) ^ (-(d : ℤ))) * (volume : Measure (Point d)).real (unitBall d))
      = ∑ _k ∈ Finset.range N,
          ENNReal.ofReal ((1 - (2 : ℝ) ^ (-(d : ℤ))) * (volume : Measure (Point d)).real (unitBall d)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg N), mul_assoc]
    _ ≤ ∑ k ∈ Finset.range N, ∫⁻ x in S k, ENNReal.ofReal (‖x‖ ^ (-(d : ℝ))) :=
        Finset.sum_le_sum fun k _ => hshell_ge k
    _ = ∫⁻ x in ⋃ k ∈ Finset.range N, S k, ENNReal.ofReal (‖x‖ ^ (-(d : ℝ))) := by
        rw [lintegral_biUnion_finset (fun i _ j _ hij => hdisj hij) (fun k _ => hS_meas k)]
    _ ≤ _ := lintegral_mono_set hsub

/-! ### Module 1b: Partial derivatives, Laplacian, coordinate IBP, and Lebesgue differentiation -/

private def partialDeriv {d : ℕ} (i : Fin d) (φ : Point d → ℝ) (x : Point d) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single i 1)

private def lap {d : ℕ} (φ : Point d → ℝ) (x : Point d) : ℝ :=
  ∑ i : Fin d, partialDeriv i (partialDeriv i φ) x

private lemma point_eq_sum_single {d : ℕ} (v : Point d) :
    v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

private lemma fderiv_eq_sum_partialDeriv {d : ℕ} {φ : Point d → ℝ} {x : Point d} (v : Point d) :
    fderiv ℝ φ x v = ∑ i : Fin d, partialDeriv i φ x * v i := by
  conv_lhs => rw [point_eq_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm, partialDeriv]

private lemma gradient_apply {d : ℕ} (φ : Point d → ℝ) (x : Point d) (i : Fin d) :
    gradient φ x i = partialDeriv i φ x := by
  have h1 : ⟪gradient φ x, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = partialDeriv i φ x := by
    rw [inner_gradient_left, partialDeriv]
  rw [EuclideanSpace.inner_single_right] at h1
  simpa using h1

private lemma partialDeriv_mul_of_mem {d : ℕ} (i : Fin d) {u v : Point d → ℝ} {x : Point d}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialDeriv i (fun y => u y * v y) x =
      partialDeriv i u x * v x + u x * partialDeriv i v x := by
  simp only [partialDeriv]
  have h := (hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv
  rw [show (fun y => u y * v y) = u * v from rfl, h]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma contDiff_partialDeriv {d : ℕ} {n : WithTop ℕ∞} (i : Fin d) {φ : Point d → ℝ}
    (hφ : ContDiff ℝ (n + 1) φ) : ContDiff ℝ n (partialDeriv i φ) := by
  have h1 : ContDiff ℝ n (fun x => fderiv ℝ φ x) := hφ.fderiv_right (by simp)
  exact h1.clm_apply contDiff_const

private lemma contDiffOn_partialDeriv {d : ℕ} {n : WithTop ℕ∞} (i : Fin d) {U : Set (Point d)}
    (hU : IsOpen U) {φ : Point d → ℝ} (hφ : ContDiffOn ℝ (n + 1) φ U) :
    ContDiffOn ℝ n (partialDeriv i φ) U := by
  have h1 : ContDiffOn ℝ n (fun x => fderivWithin ℝ φ U x) U :=
    hφ.fderivWithin hU.uniqueDiffOn (by simp)
  have h2 : ContDiffOn ℝ n (fun x => fderivWithin ℝ φ U x (EuclideanSpace.single i 1)) U :=
    h1.clm_apply contDiffOn_const
  refine h2.congr fun x hx => ?_
  rw [partialDeriv, fderivWithin_of_isOpen hU hx]

private lemma tsupport_partialDeriv_subset {d : ℕ} (i : Fin d) (φ : Point d → ℝ) :
    tsupport (partialDeriv i φ) ⊆ tsupport φ := by
  refine closure_minimal (fun x hx => ?_) isClosed_closure
  by_contra hx'
  have hnhds : (tsupport φ)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx'
  have heq : φ =ᶠ[𝓝 x] 0 := Filter.mem_of_superset hnhds fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hfd : fderiv ℝ φ x = 0 := by rw [heq.fderiv_eq]; simp
  exact hx (by simp [partialDeriv, hfd])

private lemma hasCompactSupport_partialDeriv {d : ℕ} (i : Fin d) {φ : Point d → ℝ}
    (hφ : HasCompactSupport φ) : HasCompactSupport (partialDeriv i φ) :=
  hφ.of_isClosed_subset isClosed_closure (tsupport_partialDeriv_subset i φ)

private lemma integral_partialDeriv_eq_zero {d : ℕ} (i : Fin d) {F : Point d → ℝ}
    (hF : ContDiff ℝ 1 F) (hsupp : HasCompactSupport F) :
    (∫ x : Point d, partialDeriv i F x) = 0 := by
  have hd : d ≠ 0 := (Fin.pos i).ne'
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
  have hF_deriv : ∀ x, DifferentiableAt ℝ F x := fun x => hF.differentiable (by simp) x
  have hcont_p : Continuous (partialDeriv i F) := (contDiff_partialDeriv (n := 0) i hF).continuous
  have hsupp_p : HasCompactSupport (partialDeriv i F) := hasCompactSupport_partialDeriv i hsupp
  have hint_p : Integrable (partialDeriv i F) volume := hcont_p.integrable_of_hasCompactSupport hsupp_p
  obtain ⟨R, hRpos, hRsub⟩ : ∃ R : ℝ, 0 < R ∧ tsupport F ⊆ ball (0 : Point (m + 1)) R := by
    obtain ⟨R, hR⟩ := hsupp.isBounded.subset_ball (0 : Point (m + 1))
    exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left R 1))⟩
  let e1 := PiLp.volume_preserving_toLp (Fin (m + 1))
  let hEmb1 : MeasurableEmbedding (WithLp.toLp (2 : ℝ≥0∞) : (Fin (m + 1) → ℝ) → Point (m + 1)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding
  let e2 := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure ℝ)) i).symm
  have hint1 : Integrable (fun x : Fin (m + 1) → ℝ => partialDeriv i F (WithLp.toLp 2 x))
      (Measure.pi fun _ => (volume : Measure ℝ)) := by
    exact (e1.integrable_comp_emb hEmb1).mpr hint_p
  have hint2 : Integrable (fun p : ℝ × (Fin m → ℝ) =>
      partialDeriv i F (WithLp.toLp 2 (i.insertNth p.1 p.2)))
      ((volume : Measure ℝ).prod (Measure.pi fun _ => (volume : Measure ℝ))) := by
    have := e2.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)
      (g := fun x => partialDeriv i F (WithLp.toLp 2 x))
    exact this.mpr hint1
  have hstep1 : (∫ x : Point (m + 1), partialDeriv i F x) =
      ∫ x : Fin (m + 1) → ℝ, partialDeriv i F (WithLp.toLp 2 x) ∂(Measure.pi fun _ => volume) :=
    (e1.integral_comp hEmb1 (partialDeriv i F)).symm
  have hstep2 : (∫ x : Fin (m + 1) → ℝ, partialDeriv i F (WithLp.toLp 2 x) ∂(Measure.pi fun _ => volume)) =
      ∫ p : ℝ × (Fin m → ℝ), partialDeriv i F (WithLp.toLp 2 (i.insertNth p.1 p.2))
        ∂((volume : Measure ℝ).prod (Measure.pi fun _ => volume)) := by
    simpa [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv] using
      (e2.integral_comp' (g := fun x => partialDeriv i F (WithLp.toLp 2 x))).symm
  rw [hstep1, hstep2, integral_prod_symm _ hint2]
  refine integral_eq_zero_of_ae (ae_of_all _ fun y => ?_)
  let γ : ℝ → Point (m + 1) := fun t => WithLp.toLp 2 (i.insertNth t y)
  have hγ_eq : ∀ t : ℝ, γ t = γ 0 + t • EuclideanSpace.single i (1 : ℝ) := fun t => by
    ext j
    simp only [γ, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    by_cases hji : j = i
    · subst hji; simp
    · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
      simp [Fin.succAbove_ne]
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (EuclideanSpace.single i (1 : ℝ)) t := fun t => by
    have h1 : HasDerivAt (fun s : ℝ => γ 0 + s • EuclideanSpace.single i (1 : ℝ))
        ((1 : ℝ) • EuclideanSpace.single i (1 : ℝ)) t :=
      ((hasDerivAt_id t).smul_const (EuclideanSpace.single i (1 : ℝ))).const_add (γ 0)
    rw [one_smul] at h1
    exact h1.congr_of_eventuallyEq (Eventually.of_forall hγ_eq)
  have hFγ_deriv : ∀ t : ℝ, HasDerivAt (fun s => F (γ s)) (partialDeriv i F (γ t)) t := fun t => by
    have := (hF_deriv (γ t)).hasFDerivAt.comp_hasDerivAt t (hγ_deriv t)
    exact this
  have hFγ_zero : ∀ t : ℝ, R ≤ |t| → F (γ t) = 0 := fun t ht => by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hlt : ‖γ t‖ < R := by simpa [mem_ball] using hRsub hmem
    have hle : |t| ≤ ‖γ t‖ := by
      have h1 : ‖(γ t) i‖ ≤ ‖γ t‖ := PiLp.norm_apply_le (γ t) i
      simpa [γ, Real.norm_eq_abs] using h1
    linarith
  have hpγ_zero : ∀ t : ℝ, R ≤ |t| → partialDeriv i F (γ t) = 0 := fun t ht => by
    apply image_eq_zero_of_notMem_tsupport
    intro hmem
    have hmem' : γ t ∈ tsupport F := tsupport_partialDeriv_subset i F hmem
    have hlt : ‖γ t‖ < R := by simpa [mem_ball] using hRsub hmem'
    have hle : |t| ≤ ‖γ t‖ := by
      have h1 : ‖(γ t) i‖ ≤ ‖γ t‖ := PiLp.norm_apply_le (γ t) i
      simpa [γ, Real.norm_eq_abs] using h1
    linarith
  have hsupp_sub : Function.support (fun t => partialDeriv i F (γ t)) ⊆ Ioc (-R) R := fun t ht => by
    by_contra hnot
    refine ht (hpγ_zero t ?_)
    simp only [mem_Ioc, not_and_or, not_lt, not_le] at hnot
    rcases hnot with h | h
    · rw [abs_of_nonpos (by linarith)]; linarith
    · rw [abs_of_pos (by linarith)]; linarith
  have hcont_line : Continuous (fun t => partialDeriv i F (γ t)) :=
    hcont_p.comp (continuous_const.add (continuous_id.smul continuous_const) |>.congr fun t => (hγ_eq t).symm)
  have heq_int : (∫ t : ℝ, partialDeriv i F (γ t)) = ∫ t in (-R)..R, partialDeriv i F (γ t) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      by_contra fun hne => ht (hsupp_sub hne)).symm
  change (∫ t : ℝ, partialDeriv i F (γ t)) = 0
  rw [heq_int, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hFγ_deriv t)
    (hcont_line.intervalIntegrable _ _)]
  rw [hFγ_zero R (by rw [abs_of_pos hRpos]), hFγ_zero (-R) (by rw [abs_neg, abs_of_pos hRpos]), sub_self]

private lemma contDiff_mul_of_tsupport_subset {d : ℕ} {n : WithTop ℕ∞} {U : Set (Point d)}
    (hU : IsOpen U) {u v : Point d → ℝ} (hu : ContDiffOn ℝ n u U) (hv : ContDiff ℝ n v)
    (hsub : tsupport v ⊆ U) : ContDiff ℝ n (fun x => u x * v x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact (hu.contDiffAt (hU.mem_nhds hx)).mul hv.contDiffAt
  · have hx' : x ∉ tsupport v := fun h => hx (hsub h)
    have hnhds : (tsupport v)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx'
    have heq : (fun y => u y * v y) =ᶠ[𝓝 x] 0 :=
      Filter.mem_of_superset hnhds fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
    exact contDiffAt_const.congr_of_eventuallyEq heq

private lemma ibp_coord {d : ℕ} (i : Fin d) {U : Set (Point d)} (hU : IsOpen U)
    {u v : Point d → ℝ} (hu : ContDiffOn ℝ 1 u U) (hv : ContDiff ℝ 1 v)
    (hsupp : HasCompactSupport v) (hsub : tsupport v ⊆ U) :
    (∫ x : Point d, partialDeriv i u x * v x) = -(∫ x : Point d, u x * partialDeriv i v x) := by
  have huv_cd : ContDiff ℝ 1 (fun x => u x * v x) :=
    contDiff_mul_of_tsupport_subset hU hu hv hsub
  have huv_supp : HasCompactSupport (fun x => u x * v x) := hsupp.mul_left
  have hzero := integral_partialDeriv_eq_zero i huv_cd huv_supp
  have hprod : ∀ x, partialDeriv i (fun y => u y * v y) x =
      partialDeriv i u x * v x + u x * partialDeriv i v x := fun x => by
    by_cases hx : x ∈ U
    · exact partialDeriv_mul_of_mem i ((hu.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
        (hv.differentiable (by simp) x)
    · have hx' : x ∉ tsupport v := fun h => hx (hsub h)
      have hnhds : (tsupport v)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx'
      have hv0 : v x = 0 := image_eq_zero_of_notMem_tsupport hx'
      have hpv0 : partialDeriv i v x = 0 :=
        image_eq_zero_of_notMem_tsupport (fun h => hx' (tsupport_partialDeriv_subset i v h))
      have hpuv0 : partialDeriv i (fun y => u y * v y) x = 0 := by
        have heq : (fun y => u y * v y) =ᶠ[𝓝 x] 0 :=
          Filter.mem_of_superset hnhds fun y hy => by simp [image_eq_zero_of_notMem_tsupport hy]
        simp [partialDeriv, heq.fderiv_eq]
      rw [hv0, hpv0, hpuv0]; ring
  have hint1 : Integrable (fun x => partialDeriv i u x * v x) volume := by
    have hcd1 : ContDiff ℝ 0 (fun x => partialDeriv i u x * v x) :=
      contDiff_mul_of_tsupport_subset hU (contDiffOn_partialDeriv (n := 0) i hU hu)
        (hv.of_le (by simp)) hsub
    exact hcd1.continuous.integrable_of_hasCompactSupport hsupp.mul_left
  have hint2 : Integrable (fun x => u x * partialDeriv i v x) volume := by
    have hcd2 : ContDiff ℝ 0 (fun x => u x * partialDeriv i v x) :=
      contDiff_mul_of_tsupport_subset hU (hu.of_le (by simp))
        (contDiff_partialDeriv (n := 0) i hv) ((tsupport_partialDeriv_subset i v).trans hsub)
    exact hcd2.continuous.integrable_of_hasCompactSupport (hasCompactSupport_partialDeriv i hsupp).mul_left
  simp_rw [hprod] at hzero
  rw [integral_add hint1 hint2] at hzero
  linarith

private lemma setIntegral_eq_integral_of_tsupport_subset {d : ℕ} {s : Set (Point d)}
    {f : Point d → ℝ} (hsub : tsupport f ⊆ s) :
    (∫ x in s, f x) = ∫ x, f x :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun _ hx =>
    image_eq_zero_of_notMem_tsupport fun h => hx (hsub h)

private lemma ibp_grad_lap_unitBall {d : ℕ} {u v : Point d → ℝ}
    (hu : ContDiffOn ℝ 2 u (unitBall d)) (hv : testFunction v) :
    (∫ x in unitBall d, lap u x * v x) = -(∫ x in unitBall d, fderiv ℝ v x (gradient u x)) := by
  have hv_supp : HasCompactSupport v := hv.2.1
  have hv_sub : tsupport v ⊆ unitBall d := hv.2.2
  have hv1 : ContDiff ℝ 1 v := hv.1.of_le (by simp)
  have hu1 : ContDiffOn ℝ 1 u (unitBall d) := hu.of_le (by simp)
  have hint_term : ∀ i : Fin d, Integrable (fun x => partialDeriv i (partialDeriv i u) x * v x) volume := fun i => by
    have hcd : ContDiff ℝ 0 (fun x => partialDeriv i (partialDeriv i u) x * v x) :=
      contDiff_mul_of_tsupport_subset isOpen_ball
        (contDiffOn_partialDeriv (n := 0) i isOpen_ball (contDiffOn_partialDeriv (n := 1) i isOpen_ball hu))
        (hv.1.of_le (by simp)) hv_sub
    exact hcd.continuous.integrable_of_hasCompactSupport hv_supp.mul_left
  have hint_rhs : ∀ i : Fin d, Integrable (fun x => partialDeriv i u x * partialDeriv i v x) volume := fun i => by
    have hcd : ContDiff ℝ 0 (fun x => partialDeriv i u x * partialDeriv i v x) :=
      contDiff_mul_of_tsupport_subset isOpen_ball (contDiffOn_partialDeriv (n := 0) i isOpen_ball hu1)
        (contDiff_partialDeriv (n := 0) i hv1) ((tsupport_partialDeriv_subset i v).trans hv_sub)
    exact hcd.continuous.integrable_of_hasCompactSupport (hasCompactSupport_partialDeriv i hv_supp).mul_left
  have h1 : (∫ x in unitBall d, lap u x * v x) = ∫ x, lap u x * v x :=
    setIntegral_eq_integral_of_tsupport_subset
      (show tsupport (lap u * v) ⊆ unitBall d from tsupport_mul_subset_right.trans hv_sub)
  have h2 : (∫ x in unitBall d, fderiv ℝ v x (gradient u x)) = ∫ x, fderiv ℝ v x (gradient u x) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_
    rw [fderiv_eq_sum_partialDeriv]
    refine Finset.sum_eq_zero fun i _ => ?_
    have : partialDeriv i v x = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => hx (hv_sub (tsupport_partialDeriv_subset i v h))
    simp [this]
  rw [h1, h2]
  simp only [lap, Finset.sum_mul, fderiv_eq_sum_partialDeriv, gradient_apply]
  rw [integral_finsetSum _ fun i _ => hint_term i,
    integral_finsetSum _ fun i _ => (hint_rhs i).congr (ae_of_all _ fun _ => mul_comm _ _),
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ibp_coord i isOpen_ball (contDiffOn_partialDeriv (n := 1) i isOpen_ball hu) hv1 hv_supp hv_sub]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

private lemma testFunction_dirichletSolution_self {d : ℕ} {u : Point d → ℝ} (hu : testFunction u) :
    dirichletSolution u (lap u) (gradient u) := by
  have hu2 : ContDiff ℝ 2 u := hu.1.of_le (by
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top)
  have hcont_u : Continuous u := hu.1.continuous
  have hcont_g : Continuous (gradient u) := by
    have hfd : Continuous (fun x => fderiv ℝ u x) := (hu2.fderiv_right (m := 0) (by norm_num)).continuous
    exact ((InnerProductSpace.toDual ℝ (Point d)).symm.continuous.comp hfd).congr fun x => by
      simp only [Function.comp_apply, ← toDual_gradient, LinearIsometryEquiv.symm_apply_apply]
  have hcont_lap : Continuous (lap u) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact (contDiff_partialDeriv (n := 0) i (contDiff_partialDeriv (n := 1) i hu2)).continuous
  refine ⟨⟨hcont_u.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Point d) 1) |>.mono_set ball_subset_closedBall,
    hcont_g.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Point d) 1) |>.mono_set ball_subset_closedBall,
    fun _ => u, fun _ => hu, ?_⟩,
    hcont_lap.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Point d) 1) |>.mono_set ball_subset_closedBall,
    fun φ hφ => ibp_grad_lap_unitBall hu2.contDiffOn hφ⟩
  simp

/-- Fundamental lemma of calculus of variations on an open set `s` via bump-function convolution. -/
private lemma ae_eq_zero_of_forall_test_mul_eq_zero {d : ℕ} {s : Set (Point d)} (hs : IsOpen s)
    {h : Point d → ℝ} (hh : IntegrableOn h s volume)
    (hzero : ∀ ψ : Point d → ℝ, ContDiff ℝ ∞ ψ → IsCompact (tsupport ψ) → tsupport ψ ⊆ s →
      (∫ x in s, h x * ψ x) = 0) :
    ∀ᵐ x ∂(volume.restrict s), h x = 0 := by
  let φ : ℕ → ContDiffBump (0 : Point d) := fun n =>
    ⟨1 / (2 * ((n : ℝ) + 1)), 1 / ((n : ℝ) + 1), by positivity, by
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ (by positivity) hn]; linarith⟩
  have hφ_lim : Tendsto (fun n => (φ n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hφ_ratio : ∀ᶠ n in atTop, (φ n).rOut ≤ (2 : ℝ) * (φ n).rIn :=
    Eventually.of_forall fun n => by
      show 1 / ((n : ℝ) + 1) ≤ 2 * (1 / (2 * ((n : ℝ) + 1)))
      have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp; linarith
  let g : Point d → ℝ := s.indicator h
  have hg_int : Integrable g volume := (integrable_indicator_iff hs.measurableSet).mpr hh
  have hae := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (μ := (volume : Measure (Point d))) hφ_lim hφ_ratio hg_int.locallyIntegrable
  rw [ae_restrict_iff' hs.measurableSet]
  filter_upwards [hae] with x₀ hx₀ hx₀s
  obtain ⟨δ, hδpos, hδsub⟩ := Metric.isOpen_iff.mp hs x₀ hx₀s
  have hev_zero : ∀ᶠ n in atTop,
      convolution ((φ n).normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume x₀ = 0 := by
    filter_upwards [(tendsto_order.mp hφ_lim).2 δ hδpos] with n hn
    let ψ : Point d → ℝ := fun y => (φ n).normed volume (x₀ - y)
    have hψ_cd : ContDiff ℝ ∞ ψ :=
      ((φ n).contDiff_normed (μ := volume)).comp (contDiff_const.sub contDiff_id)
    have hψ_sub : tsupport ψ ⊆ closedBall x₀ (φ n).rOut := by
      refine closure_minimal (fun y hy => ?_) isClosed_closedBall
      have hne : (φ n).normed volume (x₀ - y) ≠ 0 := hy
      have hmem : x₀ - y ∈ ball (0 : Point d) (φ n).rOut := by
        rwa [← (φ n).support_normed_eq (μ := volume)]
      simp only [mem_ball, dist_zero_right] at hmem
      simpa [mem_closedBall, dist_eq_norm_sub'] using hmem.le
    have hψ_in_s : tsupport ψ ⊆ s :=
      hψ_sub.trans ((closedBall_subset_ball hn).trans hδsub)
    have hψ_comp : IsCompact (tsupport ψ) :=
      (isCompact_closedBall x₀ (φ n).rOut).of_isClosed_subset isClosed_closure hψ_sub
    have hconv : convolution ((φ n).normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume x₀ =
        ∫ y in s, h y * ψ y := by
      rw [convolution_eq_swap]
      simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul, g]
      rw [← integral_indicator hs.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      by_cases hy : y ∈ s
      · simp [hy, ψ, mul_comm]
      · simp [hy]
    rw [hconv]
    exact hzero ψ hψ_cd hψ_comp hψ_in_s
  have hlim0 : Tendsto (fun n =>
      convolution ((φ n).normed volume) g (ContinuousLinearMap.lsmul ℝ ℝ) volume x₀)
      atTop (𝓝 0) := tendsto_const_nhds.congr' (hev_zero.mono fun _ h => h.symm)
  have hg0 : g x₀ = 0 := tendsto_nhds_unique hx₀ hlim0
  simpa [g, hx₀s] using hg0

/-! ### Module 2: Exact 1D bound (`d = 1`) -/

private def toPoint1 (t : ℝ) : Point 1 :=
  WithLp.toLp 2 (fun _ : Fin 1 => t)

private lemma toPoint1_apply (t : ℝ) (i : Fin 1) : toPoint1 t i = t := rfl

private lemma toPoint1_coord (x : Point 1) : toPoint1 (x 0) = x := by
  ext i; fin_cases i; rfl

private lemma norm_toPoint1 (t : ℝ) : ‖toPoint1 t‖ = |t| := by
  rw [PiLp.norm_eq_of_L2]
  simp [toPoint1, Real.sqrt_sq_eq_abs]

private lemma norm_point1 (x : Point 1) : ‖x‖ = |x 0| := by
  conv_lhs => rw [← toPoint1_coord x]
  exact norm_toPoint1 (x 0)

private lemma toPoint1_eq_smul :
    toPoint1 = fun s : ℝ => s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := by
  ext s i; fin_cases i
  simp [toPoint1, PiLp.smul_apply]

private lemma continuous_toPoint1 : Continuous toPoint1 := by
  rw [toPoint1_eq_smul]; exact continuous_id.smul continuous_const

private lemma contDiff_toPoint1 : ContDiff ℝ ∞ toPoint1 := by
  rw [toPoint1_eq_smul]; exact contDiff_id.smul contDiff_const

private lemma hasDerivAt_toPoint1 (t : ℝ) :
    HasDerivAt toPoint1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) t := by
  rw [toPoint1_eq_smul]
  simpa using (hasDerivAt_id t).smul_const (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))

private lemma measurePreserving_toPoint1 :
    MeasurePreserving toPoint1 (volume : Measure ℝ) (volume : Measure (Point 1)) := by
  have h1 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ).symm
      (volume : Measure ℝ) (Measure.pi fun _ : Fin 1 => (volume : Measure ℝ)) :=
    (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).symm
  have h2 := PiLp.volume_preserving_toLp (Fin 1)
  exact h2.comp h1

private lemma preimage_toPoint1_unitBall :
    toPoint1 ⁻¹' unitBall 1 = Ioo (-1 : ℝ) 1 := by
  ext t
  simp [unitBall, mem_ball, norm_toPoint1, abs_lt]

private lemma setIntegral_unitBall_eq_Ioo (h : Point 1 → ℝ) :
    (∫ x in unitBall 1, h x) = ∫ t in Ioo (-1 : ℝ) 1, h (toPoint1 t) := by
  let e : ℝ ≃ᵐ Point 1 :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he_coe : (e : ℝ → Point 1) = toPoint1 := rfl
  have hmp : MeasurePreserving e volume volume := measurePreserving_toPoint1
  rw [← preimage_toPoint1_unitBall, ← he_coe]
  exact (hmp.setIntegral_preimage_emb e.measurableEmbedding h (unitBall 1)).symm

private lemma integrableOn_unitBall_iff_Ioo (h : Point 1 → ℝ) :
    IntegrableOn h (unitBall 1) volume ↔ IntegrableOn (fun t => h (toPoint1 t)) (Ioo (-1 : ℝ) 1) volume := by
  let e : ℝ ≃ᵐ Point 1 :=
    (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans
      (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he_coe : (e : ℝ → Point 1) = toPoint1 := rfl
  have hmp : MeasurePreserving e volume volume := measurePreserving_toPoint1
  rw [← preimage_toPoint1_unitBall, ← he_coe]
  exact (hmp.integrableOn_comp_preimage e.measurableEmbedding (s := unitBall 1)).symm

private lemma testFunction_of_1d {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hcomp : IsCompact (tsupport φ)) (hsub : tsupport φ ⊆ Ioo (-1 : ℝ) 1) :
    testFunction (fun x : Point 1 => φ (x 0)) := by
  let proj : Point 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
  have hcd : ContDiff ℝ ∞ (fun x : Point 1 => φ (x 0)) := hφ.comp proj.contDiff
  have hts : tsupport (fun x : Point 1 => φ (x 0)) ⊆ toPoint1 '' tsupport φ := by
    refine closure_minimal (fun x hx => ?_) ?_
    · refine ⟨x 0, subset_closure hx, toPoint1_coord x⟩
    · have hcont : Continuous toPoint1 :=
        ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.continuous).comp
          (continuous_pi fun _ => continuous_id)
      exact (hcomp.image hcont).isClosed
  have hcont : Continuous toPoint1 :=
    ((WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.continuous).comp
      (continuous_pi fun _ => continuous_id)
  refine ⟨hcd, (hcomp.image hcont).of_isClosed_subset isClosed_closure hts, hts.trans ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  have := hsub ht
  simpa [unitBall, mem_ball, norm_toPoint1, abs_lt] using this

private lemma contDiff_intervalIntegral_left {a : ℝ} {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (fun t : ℝ => ∫ s in a..t, q s) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x => ∫ s in a..x, q s) (q t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (hq.continuous.intervalIntegrable a t)
      (hq.continuous.stronglyMeasurableAtFilter _ _)
      hq.continuous.continuousAt
  have hdiff : Differentiable ℝ (fun x => ∫ s in a..x, q s) := fun t => (hderiv t).differentiableAt
  have hderiv_eq : deriv (fun x => ∫ s in a..x, q s) = q := funext fun t => (hderiv t).deriv
  rw [contDiff_infty]
  intro n
  cases n with
  | zero => exact contDiff_zero.mpr hdiff.continuous
  | succ k =>
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = ((k : ℕ) : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_deriv]
    refine ⟨hdiff, fun h => by simp at h, ?_⟩
    rw [hderiv_eq]
    exact hq.of_le (by
      change ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_le_coe.mpr le_top)

private lemma bound_d1 {u f : Point 1 → ℝ} {g : Point 1 → Point 1}
    (hsol : dirichletSolution u f g) :
    ∀ᵐ x ∂(volume.restrict (innerBall 1)), |u x| + ‖g x‖ ≤ 6 * forcingNorm f := by
  rcases hsol with ⟨⟨hu_int, hg_int, v, hv_test, hv_lim⟩, hf_int, hweak⟩
  let U : ℝ → ℝ := fun t => u (toPoint1 t)
  let F : ℝ → ℝ := fun t => f (toPoint1 t)
  let G : ℝ → ℝ := fun t => g (toPoint1 t) 0
  have hU_int : IntegrableOn U (Ioo (-1 : ℝ) 1) volume :=
    (integrableOn_unitBall_iff_Ioo u).mp hu_int
  have hF_int : IntegrableOn F (Ioo (-1 : ℝ) 1) volume :=
    (integrableOn_unitBall_iff_Ioo f).mp hf_int
  have hG_int : IntegrableOn G (Ioo (-1 : ℝ) 1) volume := by
    let proj : Point 1 →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 1)
    have hg0 : IntegrableOn (fun x : Point 1 => g x 0) (unitBall 1) volume :=
      proj.integrable_comp hg_int
    exact (integrableOn_unitBall_iff_Ioo (fun x => g x 0)).mp hg0
  have hF_norm : (∫ t in Ioo (-1 : ℝ) 1, |F t|) = forcingNorm f := by
    rw [forcingNorm, setIntegral_unitBall_eq_Ioo]
  have hF_nonneg : 0 ≤ forcingNorm f := by
    rw [← hF_norm]; exact integral_nonneg fun _ => abs_nonneg _
  let H : ℝ → ℝ := fun t => ∫ s in (-1 : ℝ)..t, F s
  have hH_bound : ∀ t ∈ Ioo (-1 : ℝ) 1, |H t| ≤ forcingNorm f := fun t ht => by
    have hle : (-1 : ℝ) ≤ t := ht.1.le
    calc |H t| = |∫ s in Ioc (-1 : ℝ) t, F s| := by
          rw [show H t = ∫ s in (-1 : ℝ)..t, F s from rfl, intervalIntegral.integral_of_le hle]
      _ ≤ ∫ s in Ioc (-1 : ℝ) t, |F s| := abs_integral_le_integral_abs
      _ ≤ ∫ s in Ioo (-1 : ℝ) 1, |F s| := by
          have hsub : Ioc (-1 : ℝ) t ⊆ Ioo (-1 : ℝ) 1 := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
          exact setIntegral_mono_set hF_int.abs (ae_of_all _ fun _ => abs_nonneg _)
            (Eventually.of_forall hsub)
      _ = forcingNorm f := hF_norm
  have hH_cont : ContinuousOn H (Icc (-1 : ℝ) 1) := by
    have hF_i : IntervalIntegrable F volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      exact hF_int
    have h1 := intervalIntegral.continuousOn_primitive_interval' hF_i
      (show (-1 : ℝ) ∈ Set.uIcc (-1 : ℝ) 1 by rw [Set.uIcc_of_le (by norm_num)]; simp)
    rwa [Set.uIcc_of_le (by norm_num)] at h1
  have hH_int : IntegrableOn H (Ioo (-1 : ℝ) 1) volume :=
    (hH_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hGH_weak : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → IsCompact (tsupport φ) →
      tsupport φ ⊆ Ioo (-1 : ℝ) 1 →
      (∫ t in Ioo (-1 : ℝ) 1, (G t - H t) * deriv φ t) = 0 := by
    intro φ hφ hcomp hsub
    let ψ : Point 1 → ℝ := fun x => φ (x 0)
    have hψ_test : testFunction ψ := testFunction_of_1d hφ hcomp hsub
    have hw := hweak ψ hψ_test
    rw [setIntegral_unitBall_eq_Ioo, setIntegral_unitBall_eq_Ioo] at hw
    have hfd_eq : ∀ t : ℝ, fderiv ℝ ψ (toPoint1 t) (g (toPoint1 t)) = deriv φ t * G t := fun t => by
      have h1 : fderiv ℝ ψ (toPoint1 t) (g (toPoint1 t)) =
          partialDeriv (0 : Fin 1) ψ (toPoint1 t) * g (toPoint1 t) 0 := by
        rw [fderiv_eq_sum_partialDeriv, Fin.sum_univ_one]
      have h2 : partialDeriv (0 : Fin 1) ψ (toPoint1 t) = deriv φ t := by
        have hcomp_d : HasDerivAt (fun s => ψ (toPoint1 s))
            (partialDeriv (0 : Fin 1) ψ (toPoint1 t)) t :=
          ((hψ_test.1.differentiable (by simp) (toPoint1 t)).hasFDerivAt).comp_hasDerivAt t
            (hasDerivAt_toPoint1 t)
        have heq_f : (fun s => ψ (toPoint1 s)) = φ := rfl
        rw [heq_f] at hcomp_d
        exact hcomp_d.deriv.symm
      rw [h1, h2]
    have hweak1 : (∫ t in Ioo (-1 : ℝ) 1, F t * φ t) =
        -(∫ t in Ioo (-1 : ℝ) 1, G t * deriv φ t) := by
      change (∫ t in Ioo (-1 : ℝ) 1, f (toPoint1 t) * ψ (toPoint1 t)) = _
      rw [hw]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
      rw [hfd_eq t, mul_comm]
    have hdφ_cont : Continuous (deriv φ) :=
      (hφ.continuous_deriv (by
        change ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
        exact WithTop.coe_le_coe.mpr le_top))
    have hdφ_int : IntegrableOn (deriv φ) (Ioo (-1 : ℝ) 1) volume :=
      (hdφ_cont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hdφ_cont.continuousOn
    have hM_bound : ∀ t ∈ Ioo (-1 : ℝ) 1, ‖deriv φ t‖ ≤ M := fun t ht => hM t (Ioo_subset_Icc_self ht)
    have hFub : (∫ t in Ioo (-1 : ℝ) 1, H t * deriv φ t) =
        -(∫ s in Ioo (-1 : ℝ) 1, F s * φ s) := by
      let μI : Measure ℝ := volume.restrict (Ioo (-1 : ℝ) 1)
      let K : ℝ × ℝ → ℝ := fun p => if p.2 ≤ p.1 then F p.2 * deriv φ p.1 else 0
      have hK_meas : AEStronglyMeasurable K (μI.prod μI) := by
        have hF_m : AEStronglyMeasurable (fun p : ℝ × ℝ => F p.2) (μI.prod μI) :=
          hF_int.aestronglyMeasurable.comp_snd
        have hd_m : AEStronglyMeasurable (fun p : ℝ × ℝ => deriv φ p.1) (μI.prod μI) :=
          hdφ_cont.aestronglyMeasurable.comp_fst
        have hset : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
          isClosed_le continuous_snd continuous_fst |>.measurableSet
        exact (hF_m.mul hd_m).indicator hset |>.congr (ae_of_all _ fun p => by
          simp [K, Set.indicator])
      have hK_int : Integrable K (μI.prod μI) := by
        have hdom : Integrable (fun p : ℝ × ℝ => ‖deriv φ p.1‖ * ‖F p.2‖) (μI.prod μI) :=
          hdφ_int.norm.mul_prod hF_int.norm
        refine hdom.mono' hK_meas (ae_of_all _ fun p => ?_)
        dsimp [K]
        split_ifs
        · rw [abs_mul, mul_comm]
        · rw [abs_zero]; positivity
      have hLHS : (∫ p : ℝ × ℝ, K p ∂(μI.prod μI)) = ∫ t in Ioo (-1 : ℝ) 1, H t * deriv φ t := by
        rw [integral_prod K hK_int]
        refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
        have hsplit : (fun s : ℝ => K (t, s)) = (Iic t).indicator (fun s => F s * deriv φ t) := by
          ext s; simp [K, Set.indicator]
        have hinter : Iic t ∩ Ioo (-1 : ℝ) 1 = Ioc (-1 : ℝ) t := by
          ext s; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]; constructor
          · rintro ⟨hst, ⟨hs1, _⟩⟩; exact ⟨hs1, hst⟩
          · rintro ⟨hs1, hst⟩; exact ⟨hst, ⟨hs1, lt_of_le_of_lt hst ht.2⟩⟩
        change (∫ s in Ioo (-1 : ℝ) 1, K (t, s)) = H t * deriv φ t
        rw [hsplit, setIntegral_indicator measurableSet_Iic, inter_comm, hinter,
          integral_mul_const, show H t = ∫ s in (-1 : ℝ)..t, F s from rfl,
          intervalIntegral.integral_of_le ht.1.le]
      have hRHS : (∫ p : ℝ × ℝ, K p ∂(μI.prod μI)) = -(∫ s in Ioo (-1 : ℝ) 1, F s * φ s) := by
        rw [integral_prod_symm K hK_int, ← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
        have hsplit : (fun t : ℝ => K (t, s)) = (Ici s).indicator (fun t => F s * deriv φ t) := by
          ext t; simp [K, Set.indicator]
        have hinter : Ici s ∩ Ioo (-1 : ℝ) 1 = Ico s 1 := by
          ext t; simp only [mem_inter_iff, mem_Ioo, mem_Ici, mem_Ico]; constructor
          · rintro ⟨hst, ⟨_, ht1⟩⟩; exact ⟨hst, ht1⟩
          · rintro ⟨hst, ht1⟩; exact ⟨hst, ⟨lt_of_lt_of_le hs.1 hst, ht1⟩⟩
        change (∫ t in Ioo (-1 : ℝ) 1, K (t, s)) = -(F s * φ s)
        rw [hsplit, setIntegral_indicator measurableSet_Ici, inter_comm, hinter,
          integral_Ico_eq_integral_Ioc, integral_const_mul,
          ← intervalIntegral.integral_of_le hs.2.le,
          intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ => (hφ.differentiable (by simp) t).hasDerivAt)
            (hdφ_cont.intervalIntegrable s 1)]
        have hφ1 : φ 1 = 0 :=
          image_eq_zero_of_notMem_tsupport fun h => (lt_irrefl (1 : ℝ)) (hsub h).2
        rw [hφ1]; ring
      rw [← hLHS, hRHS]
    have hintG : IntegrableOn (fun t => G t * deriv φ t) (Ioo (-1 : ℝ) 1) volume := by
      refine (hG_int.norm.const_mul (max M 0)).mono'
        (hG_int.aestronglyMeasurable.mul hdφ_int.aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => ?_))
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM_bound t ht).trans (le_max_left _ _)) (norm_nonneg _)
    have hintH : IntegrableOn (fun t => H t * deriv φ t) (Ioo (-1 : ℝ) 1) volume := by
      refine (hH_int.norm.const_mul (max M 0)).mono'
        (hH_int.aestronglyMeasurable.mul hdφ_int.aestronglyMeasurable)
        ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => ?_))
      rw [norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hM_bound t ht).trans (le_max_left _ _)) (norm_nonneg _)
    calc (∫ t in Ioo (-1 : ℝ) 1, (G t - H t) * deriv φ t)
        = (∫ t in Ioo (-1 : ℝ) 1, G t * deriv φ t) - ∫ t in Ioo (-1 : ℝ) 1, H t * deriv φ t := by
          simp_rw [sub_mul]; exact integral_sub hintG hintH
      _ = 0 := by linarith
  -- Du Bois-Reymond: `G - H = c` a.e. on `(-1, 1)`
  let η_bump : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let η : ℝ → ℝ := η_bump.normed volume
  have hη_cd : ContDiff ℝ ∞ η := η_bump.contDiff_normed
  have hη_sub : tsupport η ⊆ closedBall (0 : ℝ) (1 / 2) := by
    refine closure_minimal (fun t ht => ?_) isClosed_closedBall
    have hmem : t ∈ ball (0 : ℝ) (1 / 2) := by
      rwa [← η_bump.support_normed_eq (μ := volume)]
    exact ball_subset_closedBall hmem
  have hη_in : tsupport η ⊆ Ioo (-1 : ℝ) 1 := hη_sub.trans fun t ht => by
    simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
    exact abs_lt.mp (lt_of_le_of_lt ht (by norm_num))
  have hη_int1 : (∫ t in Ioo (-1 : ℝ) 1, η t) = 1 := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      image_eq_zero_of_notMem_tsupport fun h => ht (hη_in h)]
    exact η_bump.integral_normed
  let c : ℝ := ∫ t in Ioo (-1 : ℝ) 1, (G t - H t) * η t
  have hGH_eq_c : ∀ᵐ t ∂(volume.restrict (Ioo (-1 : ℝ) 1)), G t - H t = c := by
    have h1d_zero : ∀ ψ : Point 1 → ℝ, ContDiff ℝ ∞ ψ → IsCompact (tsupport ψ) →
        tsupport ψ ⊆ unitBall 1 →
        (∫ x in unitBall 1, (G (x 0) - H (x 0) - c) * ψ x) = 0 := by
      intro ψ hψ hcomp hsub
      let θ : ℝ → ℝ := fun t => ψ (toPoint1 t)
      have hθ_cd : ContDiff ℝ ∞ θ := hψ.comp contDiff_toPoint1
      have hθ_pre : tsupport θ ⊆ toPoint1 ⁻¹' tsupport ψ :=
        closure_minimal (fun t ht => subset_closure ht) (isClosed_closure.preimage continuous_toPoint1)
      have hθ_sub : tsupport θ ⊆ Ioo (-1 : ℝ) 1 :=
        hθ_pre.trans (by rw [← preimage_toPoint1_unitBall]; exact preimage_mono hsub)
      have hθ_comp : IsCompact (tsupport θ) := by
        have hcont_c : Continuous (fun x : Point 1 => x 0) := (EuclideanSpace.proj (0 : Fin 1)).continuous
        have hts : tsupport θ ⊆ (fun x : Point 1 => x 0) '' tsupport ψ := fun t ht =>
          ⟨toPoint1 t, hθ_pre ht, rfl⟩
        exact (hcomp.image hcont_c).of_isClosed_subset isClosed_closure hts
      -- Find `R ∈ (0, 1)` with `tsupport θ ∪ tsupport η ⊆ Ioo (-R) R`
      have hK_comp : IsCompact (tsupport θ ∪ tsupport η) :=
        hθ_comp.union ((isCompact_closedBall (0 : ℝ) (1 / 2)).of_isClosed_subset isClosed_closure hη_sub)
      have hK_sub : tsupport θ ∪ tsupport η ⊆ Ioo (-1 : ℝ) 1 := union_subset hθ_sub hη_in
      obtain ⟨R, hRpos, hRlt1, hKR⟩ : ∃ R : ℝ, 0 < R ∧ R < 1 ∧ tsupport θ ∪ tsupport η ⊆ Ioo (-R) R := by
        by_cases hne : (tsupport θ ∪ tsupport η).Nonempty
        · obtain ⟨t₀, ht₀, hmax⟩ := hK_comp.exists_isMaxOn hne continuous_abs.continuousOn
          have ht₀_lt : |t₀| < 1 := abs_lt.mpr (hK_sub ht₀)
          refine ⟨(|t₀| + 1) / 2, by linarith [abs_nonneg t₀], by linarith, fun t ht => ?_⟩
          have hle : |t| ≤ |t₀| := hmax ht
          exact abs_lt.mp (by linarith)
        · exact ⟨1 / 2, by norm_num, by norm_num, by simp [Set.not_nonempty_iff_eq_empty.mp hne]⟩
      let lam : ℝ := ∫ t in Ioo (-1 : ℝ) 1, θ t
      let q : ℝ → ℝ := fun s => θ s - lam * η s
      let φ : ℝ → ℝ := fun t => ∫ s in (-1 : ℝ)..t, q s
      have hq_cd : ContDiff ℝ ∞ q := hθ_cd.sub (contDiff_const.mul hη_cd)
      have hq_zero_out : ∀ s : ℝ, s ∉ Ioo (-R) R → q s = 0 := fun s hs => by
        have hs1 : s ∉ tsupport θ := fun h => hs (hKR (Or.inl h))
        have hs2 : s ∉ tsupport η := fun h => hs (hKR (Or.inr h))
        simp [q, image_eq_zero_of_notMem_tsupport hs1, image_eq_zero_of_notMem_tsupport hs2]
      have hq_int0 : (∫ s in (-1 : ℝ)..1, q s) = 0 := by
        rw [intervalIntegral.integral_of_le (by norm_num), integral_Ioc_eq_integral_Ioo]
        have hθ_i : IntegrableOn θ (Ioo (-1 : ℝ) 1) volume :=
          (hθ_cd.continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        have hη_i : IntegrableOn η (Ioo (-1 : ℝ) 1) volume :=
          (hη_cd.continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
        simp only [q]
        rw [integral_sub hθ_i (hη_i.const_mul lam), integral_const_mul, hη_int1]; ring
      have hφ_cd : ContDiff ℝ ∞ φ := contDiff_intervalIntegral_left hq_cd
      have hφ_deriv : ∀ t : ℝ, deriv φ t = q t := fun t =>
        (intervalIntegral.integral_hasDerivAt_right (hq_cd.continuous.intervalIntegrable (-1) t)
          (hq_cd.continuous.stronglyMeasurableAtFilter _ _) hq_cd.continuous.continuousAt).deriv
      have hφ_sub : tsupport φ ⊆ closedBall (0 : ℝ) R := by
        refine closure_minimal (fun t ht => ?_) isClosed_closedBall
        by_contra hnot
        simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs, not_le] at hnot
        have hφ0 : φ t = 0 := by
          rcases lt_or_gt_of_ne (show t ≠ 0 from fun h0 => by rw [h0, abs_zero] at hnot; linarith) with hneg | hpos
          · have ht_lt : t < -R := by rw [abs_of_neg hneg] at hnot; linarith
            dsimp [φ]
            have hcongr : (∫ s in (-1 : ℝ)..t, q s) = ∫ _ in (-1 : ℝ)..t, (0 : ℝ) := by
              refine intervalIntegral.integral_congr fun s hs => ?_
              apply hq_zero_out
              intro hmem
              rw [Set.mem_uIcc] at hs
              rcases hs with ⟨_, hst⟩ | ⟨hst, _⟩ <;> linarith [hmem.1]
            rw [hcongr, intervalIntegral.integral_zero]
          · have ht_gt : R < t := by rw [abs_of_pos hpos] at hnot; linarith
            have hadd := intervalIntegral.integral_add_adjacent_intervals
              (μ := volume) (hq_cd.continuous.intervalIntegrable (-1) 1)
              (hq_cd.continuous.intervalIntegrable 1 t)
            have htail : (∫ s in (1 : ℝ)..t, q s) = 0 := by
              have hcongr : (∫ s in (1 : ℝ)..t, q s) = ∫ _ in (1 : ℝ)..t, (0 : ℝ) := by
                refine intervalIntegral.integral_congr fun s hs => ?_
                apply hq_zero_out
                intro hmem
                rw [Set.mem_uIcc] at hs
                rcases hs with ⟨h1s, _⟩ | ⟨hts, _⟩ <;> linarith [hmem.2]
              rw [hcongr, intervalIntegral.integral_zero]
            dsimp [φ]; linarith
        exact ht hφ0
      have hφ_in : tsupport φ ⊆ Ioo (-1 : ℝ) 1 := hφ_sub.trans fun t ht => by
        simp only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht
        exact abs_lt.mp (lt_of_le_of_lt ht hRlt1)
      have hφ_comp : IsCompact (tsupport φ) :=
        (isCompact_closedBall (0 : ℝ) R).of_isClosed_subset isClosed_closure hφ_sub
      have hw := hGH_weak φ hφ_cd hφ_comp hφ_in
      rw [setIntegral_unitBall_eq_Ioo]
      simp_rw [toPoint1_apply]
      have hθ_int : IntegrableOn (fun t => (G t - H t) * θ t) (Ioo (-1 : ℝ) 1) volume := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ_cd.continuous.continuousOn
        refine ((hG_int.sub hH_int).norm.const_mul (max M 0)).mono'
          ((hG_int.sub hH_int).aestronglyMeasurable.mul hθ_cd.continuous.aestronglyMeasurable)
          ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => ?_))
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _))
          (norm_nonneg _)
      have hη_int' : IntegrableOn (fun t => (G t - H t) * (lam * η t)) (Ioo (-1 : ℝ) 1) volume := by
        obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
          (continuous_const.mul hη_cd.continuous).continuousOn
        refine ((hG_int.sub hH_int).norm.const_mul (max M 0)).mono'
          ((hG_int.sub hH_int).aestronglyMeasurable.mul (continuous_const.mul hη_cd.continuous).aestronglyMeasurable)
          ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun t ht => ?_))
        rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM t (Ioo_subset_Icc_self ht)).trans (le_max_left _ _))
          (norm_nonneg _)
      have hc_int : IntegrableOn (fun t => c * θ t) (Ioo (-1 : ℝ) 1) volume :=
        ((hθ_cd.continuous.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Ioo_subset_Icc_self).const_mul c
      have hw' : (∫ t in Ioo (-1 : ℝ) 1, (G t - H t) * θ t) - lam * c = 0 := by
        have hrew : (∫ t in Ioo (-1 : ℝ) 1, (G t - H t) * deriv φ t) =
            (∫ t in Ioo (-1 : ℝ) 1, (G t - H t) * θ t) -
              ∫ t in Ioo (-1 : ℝ) 1, (G t - H t) * (lam * η t) := by
          rw [← integral_sub hθ_int hη_int']
          refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
          rw [hφ_deriv t]; dsimp [q]; ring
        have hrew2 : (∫ t in Ioo (-1 : ℝ) 1, (G t - H t) * (lam * η t)) = lam * c := by
          dsimp [c]
          rw [← integral_const_mul]
          refine setIntegral_congr_fun measurableSet_Ioo fun t _ => by ring
        linarith
      calc (∫ t in Ioo (-1 : ℝ) 1, (G t - H t - c) * θ t)
          = (∫ t in Ioo (-1 : ℝ) 1, ((G t - H t) * θ t - c * θ t)) :=
            setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring
        _ = (∫ t in Ioo (-1 : ℝ) 1, (G t - H t) * θ t) - ∫ t in Ioo (-1 : ℝ) 1, c * θ t :=
            integral_sub hθ_int hc_int
        _ = (∫ t in Ioo (-1 : ℝ) 1, (G t - H t) * θ t) - lam * c := by
            rw [integral_const_mul]; dsimp [lam]; ring
        _ = 0 := hw'
    have hint_diff : IntegrableOn (fun x : Point 1 => G (x 0) - H (x 0) - c) (unitBall 1) volume := by
      rw [integrableOn_unitBall_iff_Ioo]
      simp only [toPoint1_apply]
      exact (hG_int.sub hH_int).sub (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
    have hae_ball := ae_eq_zero_of_forall_test_mul_eq_zero isOpen_ball hint_diff h1d_zero
    have hae_ioo : ∀ᵐ t ∂(volume.restrict (Ioo (-1 : ℝ) 1)), G t - H t - c = 0 := by
      have hmp : MeasurePreserving toPoint1 (volume.restrict (Ioo (-1 : ℝ) 1))
          (volume.restrict (unitBall 1)) := by
        rw [← preimage_toPoint1_unitBall]
        exact measurePreserving_toPoint1.restrict_preimage (measurableSet_unitBall 1)
      have := hmp.quasiMeasurePreserving.ae hae_ball
      filter_upwards [this] with t ht
      simpa [toPoint1_apply] using ht
    filter_upwards [hae_ioo] with t ht
    linarith
  -- Step 2: `∫_{Ioo (-1) 1} G = 0` from `v n → (u, g)` in `W^{1,1}`
  have hG_mean : (∫ t in Ioo (-1 : ℝ) 1, G t) = 0 := by
    have hV_int0 : ∀ n : ℕ, (∫ t in Ioo (-1 : ℝ) 1, gradient (v n) (toPoint1 t) 0) = 0 := fun n => by
      let V : ℝ → ℝ := fun t => v n (toPoint1 t)
      have hV_deriv : ∀ t : ℝ, HasDerivAt V (gradient (v n) (toPoint1 t) 0) t := fun t => by
        rw [gradient_apply]
        exact (((hv_test n).1.differentiable (by simp) (toPoint1 t)).hasFDerivAt).comp_hasDerivAt t
          (hasDerivAt_toPoint1 t)
      have hV_cont_d : Continuous (fun t => gradient (v n) (toPoint1 t) 0) := by
        have h1 : Continuous (partialDeriv (0 : Fin 1) (v n)) :=
          (contDiff_partialDeriv (n := 0) (0 : Fin 1)
            ((hv_test n).1.of_le (by
              change ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
              exact WithTop.coe_le_coe.mpr le_top))).continuous
        exact (h1.comp continuous_toPoint1).congr fun t => (gradient_apply (v n) (toPoint1 t) 0).symm
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hV_deriv t)
          (hV_cont_d.intervalIntegrable (-1) 1)]
      have hV1 : V 1 = 0 := image_eq_zero_of_notMem_tsupport (f := v n) fun h => by
        have := (hv_test n).2.2 h
        simp [unitBall, mem_ball, norm_toPoint1] at this
      have hVm1 : V (-1) = 0 := image_eq_zero_of_notMem_tsupport (f := v n) fun h => by
        have := (hv_test n).2.2 h
        simp [unitBall, mem_ball, norm_toPoint1] at this
      rw [hV1, hVm1, sub_self]
    have hG_le : ∀ n : ℕ, |∫ t in Ioo (-1 : ℝ) 1, G t| ≤
        ∫ x in unitBall 1, |v n x - u x| + ‖gradient (v n) x - g x‖ := fun n => by
      have hvn_g : IntegrableOn (fun t => gradient (v n) (toPoint1 t) 0) (Ioo (-1 : ℝ) 1) volume := by
        have h1 : Continuous (partialDeriv (0 : Fin 1) (v n)) :=
          (contDiff_partialDeriv (n := 0) (0 : Fin 1)
            ((hv_test n).1.of_le (by
              change ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
              exact WithTop.coe_le_coe.mpr le_top))).continuous
        exact ((h1.comp continuous_toPoint1).congr fun t => (gradient_apply (v n) (toPoint1 t) 0).symm).continuousOn.integrableOn_compact
          isCompact_Icc |>.mono_set Ioo_subset_Icc_self
      have hvn_u : IntegrableOn (v n) (unitBall 1) volume :=
        ((hv_test n).1.continuous.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Point 1) 1)).mono_set
          ball_subset_closedBall
      have hvn_grad : IntegrableOn (gradient (v n)) (unitBall 1) volume := by
        have hv1 : ContDiff ℝ 1 (v n) := (hv_test n).1.of_le (WithTop.coe_le_coe.mpr le_top)
        have hfd : Continuous (fun x => fderiv ℝ (v n) x) := (hv1.fderiv_right (m := 0) (by norm_num)).continuous
        have hcg : Continuous (gradient (v n)) :=
          ((InnerProductSpace.toDual ℝ (Point 1)).symm.continuous.comp hfd).congr fun x => by
            simp only [Function.comp_apply, ← toDual_gradient, LinearIsometryEquiv.symm_apply_apply]
        exact (hcg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Point 1) 1)).mono_set
          ball_subset_closedBall
      have heq_sub : -(∫ t in Ioo (-1 : ℝ) 1, G t) =
          ∫ t in Ioo (-1 : ℝ) 1, (gradient (v n) (toPoint1 t) 0 - G t) := by
        rw [integral_sub hvn_g hG_int, hV_int0 n, zero_sub]
      calc |∫ t in Ioo (-1 : ℝ) 1, G t|
          = |-(∫ t in Ioo (-1 : ℝ) 1, G t)| := (abs_neg _).symm
        _ = |∫ t in Ioo (-1 : ℝ) 1, (gradient (v n) (toPoint1 t) 0 - G t)| := by rw [heq_sub]
        _ ≤ ∫ t in Ioo (-1 : ℝ) 1, |gradient (v n) (toPoint1 t) 0 - G t| := abs_integral_le_integral_abs
        _ ≤ ∫ t in Ioo (-1 : ℝ) 1, (|v n (toPoint1 t) - u (toPoint1 t)| +
              ‖gradient (v n) (toPoint1 t) - g (toPoint1 t)‖) := by
            refine setIntegral_mono_on (hvn_g.sub hG_int).abs
              ((integrableOn_unitBall_iff_Ioo _).mp ((hvn_u.sub hu_int).abs.add (hvn_grad.sub hg_int).norm))
              measurableSet_Ioo fun t _ => ?_
            have hnorm : ‖gradient (v n) (toPoint1 t) - g (toPoint1 t)‖ =
                |gradient (v n) (toPoint1 t) 0 - G t| := by
              rw [norm_point1]; rfl
            linarith [abs_nonneg (v n (toPoint1 t) - u (toPoint1 t))]
        _ = ∫ x in unitBall 1, |v n x - u x| + ‖gradient (v n) x - g x‖ :=
            (setIntegral_unitBall_eq_Ioo (fun x => |v n x - u x| + ‖gradient (v n) x - g x‖)).symm
    have hle0 : |∫ t in Ioo (-1 : ℝ) 1, G t| ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds hv_lim hG_le
    exact abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))
  -- Step 3: `|c| ≤ forcingNorm f`, so `|G t| ≤ 2 * forcingNorm f` a.e.
  have hc_bound : |c| ≤ forcingNorm f := by
    have hvol2 : (volume : Measure ℝ).real (Ioo (-1 : ℝ) 1) = 2 := by
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    have h2c : (∫ t in Ioo (-1 : ℝ) 1, H t) + 2 * c = 0 := by
      have h1 : (∫ t in Ioo (-1 : ℝ) 1, G t) = ∫ t in Ioo (-1 : ℝ) 1, (H t + c) :=
        integral_congr_ae (hGH_eq_c.mono fun t ht => by linarith)
      rw [hG_mean, integral_add hH_int
        (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)),
        setIntegral_const, smul_eq_mul, hvol2] at h1
      linarith
    have hHint_bound : |∫ t in Ioo (-1 : ℝ) 1, H t| ≤ 2 * forcingNorm f := by
      calc |∫ t in Ioo (-1 : ℝ) 1, H t|
          ≤ ∫ t in Ioo (-1 : ℝ) 1, |H t| := abs_integral_le_integral_abs
        _ ≤ ∫ _ in Ioo (-1 : ℝ) 1, forcingNorm f := by
            refine setIntegral_mono_on hH_int.abs
              (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
              measurableSet_Ioo fun t ht => hH_bound t ht
        _ = 2 * forcingNorm f := by rw [setIntegral_const, smul_eq_mul, hvol2]
    have h2c_eq : 2 * c = -(∫ t in Ioo (-1 : ℝ) 1, H t) := by linarith
    have habs : |2 * c| ≤ 2 * forcingNorm f := by rw [h2c_eq, abs_neg]; exact hHint_bound
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at habs
    linarith
  have hG_bound : ∀ᵐ t ∂(volume.restrict (Ioo (-1 : ℝ) 1)), |G t| ≤ 2 * forcingNorm f := by
    filter_upwards [hGH_eq_c, ae_restrict_mem measurableSet_Ioo] with t ht htm
    have hGt : G t = H t + c := by linarith
    calc |G t| = |H t + c| := by rw [hGt]
      _ ≤ |H t| + |c| := abs_add_le _ _
      _ ≤ forcingNorm f + forcingNorm f := add_le_add (hH_bound t htm) hc_bound
      _ = 2 * forcingNorm f := by ring
  -- Step 4: `U t = ∫_{-1}^t G` a.e., so `|U t| ≤ 4 * forcingNorm f` a.e.
  let U0 : ℝ → ℝ := fun t => ∫ s in (-1 : ℝ)..t, G s
  have hU0_cont : ContinuousOn U0 (Icc (-1 : ℝ) 1) := by
    have hG_i : IntervalIntegrable G volume (-1) 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num)]
      exact hG_int
    have h1 := intervalIntegral.continuousOn_primitive_interval' hG_i
      (show (-1 : ℝ) ∈ Set.uIcc (-1 : ℝ) 1 by rw [Set.uIcc_of_le (by norm_num)]; simp)
    rwa [Set.uIcc_of_le (by norm_num)] at h1
  have hU0_int : IntegrableOn U0 (Ioo (-1 : ℝ) 1) volume :=
    (hU0_cont.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hU_eq_U0 : ∀ᵐ t ∂(volume.restrict (Ioo (-1 : ℝ) 1)), U t = U0 t := by
    have hvol2 : (volume : Measure ℝ).real (Ioo (-1 : ℝ) 1) = 2 := by
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    have hL1_le : ∀ n : ℕ, (∫ t in Ioo (-1 : ℝ) 1, |U t - U0 t|) ≤
        3 * ∫ x in unitBall 1, |v n x - u x| + ‖gradient (v n) x - g x‖ := fun n => by
      let V : ℝ → ℝ := fun t => v n (toPoint1 t)
      have hV_int : IntegrableOn V (Ioo (-1 : ℝ) 1) volume :=
        (integrableOn_unitBall_iff_Ioo (v n)).mp
          (((hv_test n).1.continuous.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Point 1) 1)).mono_set
            ball_subset_closedBall)
      have hV_grad_int : IntegrableOn (fun t => gradient (v n) (toPoint1 t) 0) (Ioo (-1 : ℝ) 1) volume := by
        have h1 : Continuous (partialDeriv (0 : Fin 1) (v n)) :=
          (contDiff_partialDeriv (n := 0) (0 : Fin 1)
            ((hv_test n).1.of_le (by
              change ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
              exact WithTop.coe_le_coe.mpr le_top))).continuous
        exact ((h1.comp continuous_toPoint1).congr fun t => (gradient_apply (v n) (toPoint1 t) 0).symm).continuousOn.integrableOn_compact
          isCompact_Icc |>.mono_set Ioo_subset_Icc_self
      have hV_ftc : ∀ t ∈ Ioo (-1 : ℝ) 1, V t = ∫ s in (-1 : ℝ)..t, gradient (v n) (toPoint1 s) 0 := fun t _ => by
        have hV_deriv : ∀ s : ℝ, HasDerivAt V (gradient (v n) (toPoint1 s) 0) s := fun s => by
          rw [gradient_apply]
          exact (((hv_test n).1.differentiable (by simp) (toPoint1 s)).hasFDerivAt).comp_hasDerivAt s
            (hasDerivAt_toPoint1 s)
        have hV_cont_d : Continuous (fun s => gradient (v n) (toPoint1 s) 0) := by
          have h1 : Continuous (partialDeriv (0 : Fin 1) (v n)) :=
            (contDiff_partialDeriv (n := 0) (0 : Fin 1)
              ((hv_test n).1.of_le (by
                change ((1 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
                exact WithTop.coe_le_coe.mpr le_top))).continuous
          exact (h1.comp continuous_toPoint1).congr fun s => (gradient_apply (v n) (toPoint1 s) 0).symm
        have hVm1 : V (-1) = 0 := image_eq_zero_of_notMem_tsupport (f := v n) fun h => by
          have := (hv_test n).2.2 h
          simp [unitBall, mem_ball, norm_toPoint1] at this
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hV_deriv s)
          (hV_cont_d.intervalIntegrable (-1) t), hVm1, sub_zero]
      have hVU0 : ∀ t ∈ Ioo (-1 : ℝ) 1, |V t - U0 t| ≤
          ∫ s in Ioo (-1 : ℝ) 1, |gradient (v n) (toPoint1 s) 0 - G s| := fun t ht => by
        rw [hV_ftc t ht]
        dsimp [U0]
        rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le,
          ← integral_sub (hV_grad_int.mono_set (fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩))
            (hG_int.mono_set (fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩))]
        calc |∫ s in Ioc (-1 : ℝ) t, (gradient (v n) (toPoint1 s) 0 - G s)|
            ≤ ∫ s in Ioc (-1 : ℝ) t, |gradient (v n) (toPoint1 s) 0 - G s| := abs_integral_le_integral_abs
          _ ≤ ∫ s in Ioo (-1 : ℝ) 1, |gradient (v n) (toPoint1 s) 0 - G s| :=
              setIntegral_mono_set (hV_grad_int.sub hG_int).abs (ae_of_all _ fun _ => abs_nonneg _)
                (Eventually.of_forall fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩)
      have hvn_grad : IntegrableOn (gradient (v n)) (unitBall 1) volume := by
        have hv1 : ContDiff ℝ 1 (v n) := (hv_test n).1.of_le (WithTop.coe_le_coe.mpr le_top)
        have hfd : Continuous (fun x => fderiv ℝ (v n) x) := (hv1.fderiv_right (m := 0) (by norm_num)).continuous
        have hcg : Continuous (gradient (v n)) :=
          ((InnerProductSpace.toDual ℝ (Point 1)).symm.continuous.comp hfd).congr fun x => by
            simp only [Function.comp_apply, ← toDual_gradient, LinearIsometryEquiv.symm_apply_apply]
        exact (hcg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Point 1) 1)).mono_set
          ball_subset_closedBall
      have hvn_u : IntegrableOn (v n) (unitBall 1) volume :=
        ((hv_test n).1.continuous.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Point 1) 1)).mono_set
          ball_subset_closedBall
      have hE_int : IntegrableOn (fun t => |V t - U t| + ‖gradient (v n) (toPoint1 t) - g (toPoint1 t)‖)
          (Ioo (-1 : ℝ) 1) volume :=
        (integrableOn_unitBall_iff_Ioo _).mp ((hvn_u.sub hu_int).abs.add (hvn_grad.sub hg_int).norm)
      have h1 : (∫ t in Ioo (-1 : ℝ) 1, |U t - U0 t|) ≤
          (∫ t in Ioo (-1 : ℝ) 1, |V t - U t|) + ∫ t in Ioo (-1 : ℝ) 1, |V t - U0 t| := by
        have hA : IntegrableOn (fun t => |V t - U t|) (Ioo (-1 : ℝ) 1) volume := (hV_int.sub hU_int).abs
        have hB : IntegrableOn (fun t => |V t - U0 t|) (Ioo (-1 : ℝ) 1) volume := (hV_int.sub hU0_int).abs
        rw [← integral_add hA hB]
        refine setIntegral_mono_on (hU_int.sub hU0_int).abs (hA.add hB) measurableSet_Ioo fun t _ => ?_
        calc |U t - U0 t| = |(V t - U0 t) - (V t - U t)| := by ring_nf
          _ ≤ |V t - U0 t| + |V t - U t| := abs_sub _ _
          _ = |V t - U t| + |V t - U0 t| := add_comm _ _
      have h2 : (∫ t in Ioo (-1 : ℝ) 1, |V t - U t|) ≤
          ∫ t in Ioo (-1 : ℝ) 1, (|V t - U t| + ‖gradient (v n) (toPoint1 t) - g (toPoint1 t)‖) :=
        setIntegral_mono_on (hV_int.sub hU_int).abs hE_int measurableSet_Ioo fun t _ => by
          linarith [norm_nonneg (gradient (v n) (toPoint1 t) - g (toPoint1 t))]
      have h3 : (∫ t in Ioo (-1 : ℝ) 1, |V t - U0 t|) ≤
          2 * ∫ t in Ioo (-1 : ℝ) 1, (|V t - U t| + ‖gradient (v n) (toPoint1 t) - g (toPoint1 t)‖) := by
        calc (∫ t in Ioo (-1 : ℝ) 1, |V t - U0 t|)
            ≤ ∫ _ in Ioo (-1 : ℝ) 1, (∫ s in Ioo (-1 : ℝ) 1, |gradient (v n) (toPoint1 s) 0 - G s|) :=
              setIntegral_mono_on (hV_int.sub hU0_int).abs
                (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne))
                measurableSet_Ioo fun t ht => hVU0 t ht
          _ = 2 * ∫ s in Ioo (-1 : ℝ) 1, |gradient (v n) (toPoint1 s) 0 - G s| := by
              rw [setIntegral_const, smul_eq_mul, hvol2]
          _ ≤ 2 * ∫ s in Ioo (-1 : ℝ) 1, (|V s - U s| + ‖gradient (v n) (toPoint1 s) - g (toPoint1 s)‖) := by
              refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
              refine setIntegral_mono_on (hV_grad_int.sub hG_int).abs hE_int measurableSet_Ioo fun s _ => ?_
              have hnorm : ‖gradient (v n) (toPoint1 s) - g (toPoint1 s)‖ =
                  |gradient (v n) (toPoint1 s) 0 - G s| := by rw [norm_point1]; rfl
              linarith [abs_nonneg (V s - U s)]
      have hE_eq : (∫ t in Ioo (-1 : ℝ) 1, (|V t - U t| + ‖gradient (v n) (toPoint1 t) - g (toPoint1 t)‖)) =
          ∫ x in unitBall 1, |v n x - u x| + ‖gradient (v n) x - g x‖ :=
        (setIntegral_unitBall_eq_Ioo (fun x => |v n x - u x| + ‖gradient (v n) x - g x‖)).symm
      linarith
    have hL1_zero : (∫ t in Ioo (-1 : ℝ) 1, |U t - U0 t|) = 0 := by
      have hle0 : (∫ t in Ioo (-1 : ℝ) 1, |U t - U0 t|) ≤ 0 :=
        le_of_tendsto_of_tendsto' tendsto_const_nhds
          (by simpa using hv_lim.const_mul 3) hL1_le
      exact le_antisymm hle0 (integral_nonneg fun _ => abs_nonneg _)
    have hae0 := (integral_eq_zero_iff_of_nonneg (fun _ => abs_nonneg _)
      (hU_int.sub hU0_int).abs).mp hL1_zero
    filter_upwards [hae0] with t ht
    exact sub_eq_zero.mp (abs_eq_zero.mp ht)
  have hU_bound : ∀ᵐ t ∂(volume.restrict (Ioo (-1 : ℝ) 1)), |U t| ≤ 4 * forcingNorm f := by
    have hvol2 : (volume : Measure ℝ).real (Ioo (-1 : ℝ) 1) = 2 := by
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]; norm_num
    have hG_L1 : (∫ s in Ioo (-1 : ℝ) 1, |G s|) ≤ 4 * forcingNorm f := by
      calc (∫ s in Ioo (-1 : ℝ) 1, |G s|)
          ≤ ∫ _ in Ioo (-1 : ℝ) 1, 2 * forcingNorm f :=
            integral_mono_ae hG_int.abs
              (integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)) hG_bound
        _ = 4 * forcingNorm f := by rw [setIntegral_const, smul_eq_mul, hvol2]; ring
    filter_upwards [hU_eq_U0, ae_restrict_mem measurableSet_Ioo] with t ht htm
    rw [ht]
    calc |U0 t| = |∫ s in Ioc (-1 : ℝ) t, G s| := by
          rw [show U0 t = ∫ s in (-1 : ℝ)..t, G s from rfl, intervalIntegral.integral_of_le htm.1.le]
      _ ≤ ∫ s in Ioc (-1 : ℝ) t, |G s| := abs_integral_le_integral_abs
      _ ≤ ∫ s in Ioo (-1 : ℝ) 1, |G s| :=
          setIntegral_mono_set hG_int.abs (ae_of_all _ fun _ => abs_nonneg _)
            (Eventually.of_forall fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 htm.2⟩)
      _ ≤ 4 * forcingNorm f := hG_L1
  -- Combine on `Ioo (-1) 1` and push forward to `innerBall 1 ⊆ unitBall 1`
  have hcomb_ioo : ∀ᵐ t ∂(volume.restrict (Ioo (-1 : ℝ) 1)),
      |U t| + |G t| ≤ 6 * forcingNorm f := by
    filter_upwards [hU_bound, hG_bound] with t hUt hGt
    linarith
  have hcomb_ball : ∀ᵐ x ∂(volume.restrict (unitBall 1)),
      |u x| + ‖g x‖ ≤ 6 * forcingNorm f := by
    let e : ℝ ≃ᵐ Point 1 :=
      (MeasurableEquiv.funUnique (Fin 1) ℝ).symm.trans
        (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
    have he_mp : MeasurePreserving e.symm (volume.restrict (unitBall 1))
        (volume.restrict (Ioo (-1 : ℝ) 1)) := by
      have hmp1 : MeasurePreserving e volume volume := measurePreserving_toPoint1
      have hsymm : MeasurePreserving e.symm volume volume := hmp1.symm
      have hpre : e.symm ⁻¹' Ioo (-1 : ℝ) 1 = unitBall 1 := by
        ext x
        change x 0 ∈ Ioo (-1 : ℝ) 1 ↔ x ∈ unitBall 1
        simp [unitBall, mem_ball, norm_point1, abs_lt]
      rw [← hpre]
      exact hsymm.restrict_preimage measurableSet_Ioo
    have := he_mp.quasiMeasurePreserving.ae hcomb_ioo
    filter_upwards [this] with x hx
    have h1 : U (e.symm x) = u x := by change u (toPoint1 (x 0)) = u x; rw [toPoint1_coord]
    have h2 : |G (e.symm x)| = ‖g x‖ := by
      change |g (toPoint1 (x 0)) 0| = ‖g x‖
      rw [toPoint1_coord, norm_point1]
    rw [h1, h2] at hx
    exact hx
  have hsub_inner : innerBall 1 ⊆ unitBall 1 := ball_subset_ball (by norm_num)
  exact ae_restrict_of_ae_restrict_of_subset hsub_inner hcomb_ball

/-! ### Module 3: Regularized radial fundamental kernels `phiEps` and Part 2 (`fail_strong_gradient`) -/

/-- Radial profile `ρ_d` with `-Δ Φ_{d,ε}(z) = c_d ε^{-d} ρ_d(ε^{-1} z)`. -/
private def rho (d : ℕ) (z : Point d) : ℝ :=
  if d = 2 then 4 * (‖z‖ ^ 2 + 1) ^ (-2 : ℝ)
  else (d : ℝ) * ((d : ℝ) - 2) * (‖z‖ ^ 2 + 1) ^ (-((d : ℝ) + 2) / 2)

private lemma rho_pos {d : ℕ} (hd : 2 ≤ d) (z : Point d) : 0 < rho d z := by
  dsimp [rho]
  split_ifs with h2
  · have hpos : 0 < ‖z‖ ^ 2 + 1 := by linarith [sq_nonneg ‖z‖]
    have := Real.rpow_pos_of_pos hpos (-2 : ℝ)
    linarith
  · have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
    have hpos : 0 < ‖z‖ ^ 2 + 1 := by linarith [sq_nonneg ‖z‖]
    have hr := Real.rpow_pos_of_pos hpos (-((d : ℝ) + 2) / 2)
    have hcoeff : 0 < (d : ℝ) * ((d : ℝ) - 2) := by nlinarith
    exact mul_pos hcoeff hr

private lemma continuous_rho (d : ℕ) : Continuous (rho d) := by
  unfold rho
  split_ifs
  · exact continuous_const.mul
      (((continuous_norm.pow 2).add continuous_const).rpow_const fun z =>
        Or.inl (ne_of_gt (by show 0 < ‖z‖ ^ 2 + 1; linarith [sq_nonneg ‖z‖])))
  · exact continuous_const.mul
      (((continuous_norm.pow 2).add continuous_const).rpow_const fun z =>
        Or.inl (ne_of_gt (by show 0 < ‖z‖ ^ 2 + 1; linarith [sq_nonneg ‖z‖])))

private lemma integrable_rho {d : ℕ} (hd : 2 ≤ d) : Integrable (rho d) volume := by
  unfold rho
  split_ifs with h2
  · subst h2
    have h := integrable_rpow_norm_sq_add_one (d := 2) (β := 4) (by norm_num)
    have heq : (fun z : Point 2 => 4 * (‖z‖ ^ 2 + 1) ^ (-2 : ℝ)) =
        fun z => 4 * (‖z‖ ^ 2 + 1) ^ (-(4 : ℝ) / 2) := by ext z; norm_num
    rw [heq]; exact h.const_mul 4
  · have h := integrable_rpow_norm_sq_add_one (d := d) (β := (d : ℝ) + 2) (by linarith)
    exact h.const_mul ((d : ℝ) * ((d : ℝ) - 2))

private lemma integral_rho_pos {d : ℕ} (hd : 2 ≤ d) : 0 < ∫ z : Point d, rho d z := by
  have hint := integrable_rho hd
  have hge : ∫ z in unitBall d, rho d z ≤ ∫ z : Point d, rho d z :=
    setIntegral_le_integral hint (ae_of_all _ fun z => (rho_pos hd z).le)
  have hlow : 0 < ∫ z in unitBall d, rho d z := by
    have hmin : ∀ z ∈ unitBall d, rho d z ≥
        (if d = 2 then 4 * (2 : ℝ) ^ (-2 : ℝ) else (d : ℝ) * ((d : ℝ) - 2) * (2 : ℝ) ^ (-((d : ℝ) + 2) / 2)) := by
      intro z hz
      have hz1 : ‖z‖ < 1 := by simpa [unitBall, mem_ball] using hz
      have hsq : ‖z‖ ^ 2 + 1 ≤ 2 := by nlinarith [norm_nonneg z]
      have hpos : 0 < ‖z‖ ^ 2 + 1 := by linarith [sq_nonneg ‖z‖]
      dsimp [rho]
      split_ifs with h2
      · exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos hsq (by norm_num)) (by norm_num)
      · have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos hpos hsq (by linarith)) (by nlinarith)
    set m : ℝ := if d = 2 then 4 * (2 : ℝ) ^ (-2 : ℝ)
      else (d : ℝ) * ((d : ℝ) - 2) * (2 : ℝ) ^ (-((d : ℝ) + 2) / 2)
    have hm_pos : 0 < m := by
      dsimp [m]; split_ifs with h2
      · positivity
      · have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
        exact mul_pos (by nlinarith) (by positivity)
    have hle : m * (volume : Measure (Point d)).real (unitBall d) ≤ ∫ z in unitBall d, rho d z := by
      calc m * (volume : Measure (Point d)).real (unitBall d)
          = ∫ _ in unitBall d, m := by rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ z in unitBall d, rho d z :=
            setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hint.integrableOn
              (measurableSet_unitBall d) fun z hz => hmin z hz
    exact lt_of_lt_of_le (mul_pos hm_pos vol_unitBall_pos) hle
  linarith

private def cConst (d : ℕ) : ℝ := (∫ z : Point d, rho d z)⁻¹

private lemma cConst_pos {d : ℕ} (hd : 2 ≤ d) : 0 < cConst d :=
  inv_pos.mpr (integral_rho_pos hd)

private def phiEps (d : ℕ) (ε : ℝ) (z : Point d) : ℝ :=
  if d = 2 then -(cConst 2) * Real.log (‖z‖ ^ 2 + ε ^ 2)
  else cConst d * (‖z‖ ^ 2 + ε ^ 2) ^ ((2 - (d : ℝ)) / 2)

/-- General radial calculus on `s(z) = ‖z‖^2 + ε^2`. -/
private lemma hasFDerivAt_norm_sq_add {d : ℕ} (ε : ℝ) (z : Point d) :
    HasFDerivAt (fun x : Point d => ‖x‖ ^ 2 + ε ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (Point d) z) z := by
  have h1 : HasFDerivAt (fun x : Point d => ‖x‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (Point d) z) z := by
    have h := (hasFDerivAt_id z).inner ℝ (hasFDerivAt_id z)
    have heq : (fun t : Point d => ⟪id t, id t⟫_ℝ) = fun x => ‖x‖ ^ 2 :=
      funext fun x => real_inner_self_eq_norm_sq x
    rw [heq] at h
    have hlin : (fderivInnerCLM ℝ (id z, id z)).comp
        ((ContinuousLinearMap.id ℝ (Point d)).prod (ContinuousLinearMap.id ℝ (Point d))) =
        (2 : ℝ) • InnerProductSpace.toDual ℝ (Point d) z := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, id_eq, smul_apply,
        InnerProductSpace.toDual_apply_apply, smul_eq_mul, real_inner_comm v z]
      ring
    exact hlin ▸ h
  simpa using h1.add_const (ε ^ 2)

private lemma partialDeriv_radial {d : ℕ} {h : ℝ → ℝ} {h' : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hh : ∀ t > 0, HasDerivAt h (h' t) t) (i : Fin d) (z : Point d) :
    partialDeriv i (fun x : Point d => h (‖x‖ ^ 2 + ε ^ 2)) z =
      2 * h' (‖z‖ ^ 2 + ε ^ 2) * z i := by
  have hs : 0 < ‖z‖ ^ 2 + ε ^ 2 := by positivity
  have hfd := (hh _ hs).comp_hasFDerivAt z (hasFDerivAt_norm_sq_add ε z)
  rw [partialDeriv]
  change (fderiv ℝ (h ∘ fun x => ‖x‖ ^ 2 + ε ^ 2) z) (EuclideanSpace.single i 1) = _
  rw [hfd.fderiv]
  simp only [smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, conj_trivial]
  ring

private lemma lap_radial {d : ℕ} {h h' h'' : ℝ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hh : ∀ t > 0, HasDerivAt h (h' t) t)
    (hh' : ∀ t > 0, HasDerivAt h' (h'' t) t) (z : Point d) :
    lap (fun x : Point d => h (‖x‖ ^ 2 + ε ^ 2)) z =
      2 * (d : ℝ) * h' (‖z‖ ^ 2 + ε ^ 2) + 4 * h'' (‖z‖ ^ 2 + ε ^ 2) * ‖z‖ ^ 2 := by
  have hs : 0 < ‖z‖ ^ 2 + ε ^ 2 := by positivity
  have hpd_eq : ∀ i : Fin d,
      partialDeriv i (fun x : Point d => h (‖x‖ ^ 2 + ε ^ 2)) =
        fun x => 2 * h' (‖x‖ ^ 2 + ε ^ 2) * x i := fun i =>
    funext fun x => partialDeriv_radial hε hh i x
  have hterm : ∀ i : Fin d,
      partialDeriv i (partialDeriv i (fun x : Point d => h (‖x‖ ^ 2 + ε ^ 2))) z =
        2 * h' (‖z‖ ^ 2 + ε ^ 2) + 4 * h'' (‖z‖ ^ 2 + ε ^ 2) * (z i) ^ 2 := fun i => by
    rw [hpd_eq i]
    have h1 := ((hh' _ hs).comp_hasFDerivAt z (hasFDerivAt_norm_sq_add ε z)).const_mul (2 : ℝ)
    let proj : Point d →L[ℝ] ℝ := EuclideanSpace.proj i
    have h2 : HasFDerivAt (fun x : Point d => proj x) proj z := proj.hasFDerivAt
    have hmul := h1.mul h2
    rw [partialDeriv]
    change (fderiv ℝ ((fun y => 2 * (h' ∘ fun x => ‖x‖ ^ 2 + ε ^ 2) y) * fun x => proj x) z)
      (EuclideanSpace.single i 1) = _
    rw [hmul.fderiv]
    have hp1 : proj (EuclideanSpace.single i (1 : ℝ)) = 1 := by
      show (EuclideanSpace.single i (1 : ℝ)) i = 1
      simp
    have hp2 : proj z = z i := rfl
    simp only [add_apply, smul_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
      EuclideanSpace.inner_single_right, conj_trivial, Function.comp_apply, hp1, hp2]
    ring
  simp only [lap, hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
  have hnorm_sq : ∑ i : Fin d, (z i) ^ 2 = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
  rw [hnorm_sq]; ring

private lemma contDiff_phiEps {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (phiEps d ε) := by
  have hsq_eq : (fun x : Point d => ‖x‖ ^ 2 + ε ^ 2) = fun x => ⟪x, x⟫_ℝ + ε ^ 2 :=
    funext fun x => by rw [real_inner_self_eq_norm_sq]
  have hs_cd : ContDiff ℝ ∞ (fun x : Point d => ‖x‖ ^ 2 + ε ^ 2) := by
    rw [hsq_eq]
    exact (contDiff_id.inner ℝ contDiff_id).add contDiff_const
  have hs_ne : ∀ x : Point d, ‖x‖ ^ 2 + ε ^ 2 ≠ 0 := fun x => ne_of_gt (by positivity)
  unfold phiEps
  split_ifs
  · exact contDiff_const.mul (hs_cd.log hs_ne)
  · exact contDiff_const.mul (hs_cd.rpow_const_of_ne hs_ne)

private lemma partialDeriv_phiEps {d : ℕ} {ε : ℝ} (hε : 0 < ε) (i : Fin d) (z : Point d) :
    partialDeriv i (phiEps d ε) z =
      if d = 2 then -(2 * cConst 2) * (‖z‖ ^ 2 + ε ^ 2)⁻¹ * z i
      else -((d : ℝ) - 2) * cConst d * (‖z‖ ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2) * z i := by
  by_cases h2 : d = 2
  · have hfun : phiEps d ε = fun x => -(cConst 2) * Real.log (‖x‖ ^ 2 + ε ^ 2) := by
      ext x; simp [phiEps, h2]
    rw [hfun, if_pos h2]
    have h := partialDeriv_radial hε
      (h := fun t => -(cConst 2) * Real.log t)
      (h' := fun t => -(cConst 2) * t⁻¹)
      (fun t ht => (Real.hasDerivAt_log ht.ne').const_mul _) i z
    rw [h]; ring
  · have hfun : phiEps d ε = fun x => cConst d * (‖x‖ ^ 2 + ε ^ 2) ^ ((2 - (d : ℝ)) / 2) := by
      ext x; simp [phiEps, h2]
    rw [hfun, if_neg h2]
    have h := partialDeriv_radial hε
      (h := fun t => cConst d * t ^ ((2 - (d : ℝ)) / 2))
      (h' := fun t => cConst d * ((2 - (d : ℝ)) / 2) * t ^ (-(d : ℝ) / 2))
      (fun t ht => by
        have hd1 := (Real.hasDerivAt_rpow_const (p := (2 - (d : ℝ)) / 2) (Or.inl ht.ne')).const_mul (cConst d)
        have hval : cConst d * ((2 - (d : ℝ)) / 2 * t ^ ((2 - (d : ℝ)) / 2 - 1)) =
            cConst d * ((2 - (d : ℝ)) / 2) * t ^ (-(d : ℝ) / 2) := by
          have hexp : (2 - (d : ℝ)) / 2 - 1 = -(d : ℝ) / 2 := by ring
          rw [hexp]; ring
        exact hval ▸ hd1) i z
    rw [h]; ring

private lemma norm_gradient_phiEps {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (z : Point d) :
    ‖gradient (phiEps d ε) z‖ =
      if d = 2 then 2 * cConst 2 * (‖z‖ ^ 2 + ε ^ 2)⁻¹ * ‖z‖
      else ((d : ℝ) - 2) * cConst d * (‖z‖ ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2) * ‖z‖ := by
  have hgrad_smul : gradient (phiEps d ε) z =
      (if d = 2 then -(2 * cConst 2) * (‖z‖ ^ 2 + ε ^ 2)⁻¹
       else -((d : ℝ) - 2) * cConst d * (‖z‖ ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2)) • z := by
    ext i
    rw [gradient_apply, partialDeriv_phiEps hε i z, PiLp.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [hgrad_smul, norm_smul, Real.norm_eq_abs]
  split_ifs with h2
  · have hc := cConst_pos (show 2 ≤ 2 by norm_num)
    have hpos : 0 < 2 * cConst 2 * (‖z‖ ^ 2 + ε ^ 2)⁻¹ := by positivity
    rw [abs_of_neg (by linarith)]; ring
  · have hc := cConst_pos hd
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
    have hpos : 0 < ((d : ℝ) - 2) * cConst d * (‖z‖ ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2) :=
      mul_pos (mul_pos (by linarith) hc) (Real.rpow_pos_of_pos (by positivity) _)
    rw [abs_of_neg (by linarith)]; ring

private lemma lap_phiEps {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (z : Point d) :
    lap (phiEps d ε) z = -(cConst d * ε ^ (-(d : ℝ)) * rho d (ε⁻¹ • z)) := by
  have hs : 0 < ‖z‖ ^ 2 + ε ^ 2 := by positivity
  have hnorm_sc : ‖ε⁻¹ • z‖ ^ 2 + 1 = (‖z‖ ^ 2 + ε ^ 2) / ε ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hε.le), mul_pow, inv_pow]
    field_simp
  by_cases h2 : d = 2
  · subst h2
    have hfun : phiEps 2 ε = fun x => -(cConst 2) * Real.log (‖x‖ ^ 2 + ε ^ 2) := by
      ext x; simp [phiEps]
    have hlap := lap_radial hε
      (h := fun t => -(cConst 2) * Real.log t)
      (h' := fun t => -(cConst 2) * t⁻¹)
      (h'' := fun t => cConst 2 * (t ^ 2)⁻¹)
      (fun t ht => (Real.hasDerivAt_log ht.ne').const_mul _)
      (fun t ht => by
        have h1 := (hasDerivAt_inv ht.ne').const_mul (-(cConst 2))
        have hval : -(cConst 2) * (-(t ^ 2)⁻¹) = cConst 2 * (t ^ 2)⁻¹ := by ring
        exact hval ▸ h1) z
    rw [hfun, hlap]
    simp only [rho, ↓reduceIte]
    rw [hnorm_sc, Real.div_rpow hs.le (by positivity)]
    have hp1 : (‖z‖ ^ 2 + ε ^ 2) ^ (-2 : ℝ) = ((‖z‖ ^ 2 + ε ^ 2) ^ 2)⁻¹ := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_ofNat]
    have hp2 : (ε ^ 2) ^ (-2 : ℝ) = (ε ^ 4)⁻¹ := by
      rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_ofNat]
      ring
    have hp3 : ε ^ (-(2 : ℕ) : ℝ) = (ε ^ 2)⁻¹ := by
      rw [show (-(2 : ℕ) : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, zpow_ofNat]
    rw [hp1, hp2, hp3]
    have hs_ne : ‖z‖ ^ 2 + ε ^ 2 ≠ 0 := hs.ne'
    have hε_ne : ε ≠ 0 := hε.ne'
    field_simp
    ring
  · have hfun : phiEps d ε = fun x => cConst d * (‖x‖ ^ 2 + ε ^ 2) ^ ((2 - (d : ℝ)) / 2) := by
      ext x; simp [phiEps, h2]
    have hlap := lap_radial hε
      (h := fun t => cConst d * t ^ ((2 - (d : ℝ)) / 2))
      (h' := fun t => cConst d * ((2 - (d : ℝ)) / 2) * t ^ (-(d : ℝ) / 2))
      (h'' := fun t => cConst d * ((d : ℝ) * ((d : ℝ) - 2) / 4) * t ^ (-((d : ℝ) + 2) / 2))
      (fun t ht => by
        have h1 := (Real.hasDerivAt_rpow_const (p := (2 - (d : ℝ)) / 2) (Or.inl ht.ne')).const_mul (cConst d)
        have hval : cConst d * ((2 - (d : ℝ)) / 2 * t ^ ((2 - (d : ℝ)) / 2 - 1)) =
            cConst d * ((2 - (d : ℝ)) / 2) * t ^ (-(d : ℝ) / 2) := by
          have hexp : (2 - (d : ℝ)) / 2 - 1 = -(d : ℝ) / 2 := by ring
          rw [hexp]; ring
        exact hval ▸ h1)
      (fun t ht => by
        have h1 := (Real.hasDerivAt_rpow_const (p := -(d : ℝ) / 2) (Or.inl ht.ne')).const_mul
          (cConst d * ((2 - (d : ℝ)) / 2))
        have hval : cConst d * ((2 - (d : ℝ)) / 2) * (-(d : ℝ) / 2 * t ^ (-(d : ℝ) / 2 - 1)) =
            cConst d * ((d : ℝ) * ((d : ℝ) - 2) / 4) * t ^ (-((d : ℝ) + 2) / 2) := by
          have hexp : -(d : ℝ) / 2 - 1 = -((d : ℝ) + 2) / 2 := by ring
          rw [hexp]; ring
        exact hval ▸ h1) z
    rw [hfun, hlap]
    simp only [rho, h2, ↓reduceIte]
    rw [hnorm_sc, Real.div_rpow hs.le (by positivity)]
    have hpow_eps : (ε ^ 2) ^ (-((d : ℝ) + 2) / 2) = ε ^ (-(d : ℝ) - 2) := by
      rw [← Real.rpow_natCast ε 2, ← Real.rpow_mul hε.le]
      congr 1; push_cast; ring
    have hpow_s : (‖z‖ ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2) =
        (‖z‖ ^ 2 + ε ^ 2) ^ (-((d : ℝ) + 2) / 2) * (‖z‖ ^ 2 + ε ^ 2) := by
      rw [← Real.rpow_add_one hs.ne']
      congr 1; ring
    have heps_ratio : ε ^ (-(d : ℝ)) / ε ^ (-(d : ℝ) - 2) = ε ^ 2 := by
      rw [← Real.rpow_sub hε]
      have : -(d : ℝ) - (-(d : ℝ) - 2) = (2 : ℕ) := by push_cast; ring
      rw [this, Real.rpow_natCast]
    rw [hpow_eps, hpow_s]
    have h1 : cConst d * ε ^ (-(d : ℝ)) * ((d : ℝ) * ((d : ℝ) - 2) *
        ((‖z‖ ^ 2 + ε ^ 2) ^ (-((d : ℝ) + 2) / 2) / ε ^ (-(d : ℝ) - 2))) =
        cConst d * ((d : ℝ) * ((d : ℝ) - 2)) * (‖z‖ ^ 2 + ε ^ 2) ^ (-((d : ℝ) + 2) / 2) *
          (ε ^ (-(d : ℝ)) / ε ^ (-(d : ℝ) - 2)) := by ring
    rw [h1, heps_ratio]
    ring

private lemma integral_neg_lap_phiEps {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    (∫ z : Point d, -(lap (phiEps d ε) z)) = 1 := by
  have hrew : (fun z : Point d => -(lap (phiEps d ε) z)) =
      fun z => cConst d * ε ^ (-(d : ℝ)) * rho d (ε⁻¹ • z) := by
    ext z; rw [lap_phiEps hd hε z, neg_neg]
  rw [hrew, integral_const_mul]
  have hsc : (∫ z : Point d, rho d (ε⁻¹ • z)) = ε ^ d * ∫ w : Point d, rho d w := by
    have huniv : ((ε • ·) '' (univ : Set (Point d))) = univ := by
      ext z; simp only [mem_image, mem_univ, true_and, iff_true]
      exact ⟨ε⁻¹ • z, by rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]⟩
    have h1 := integral_smul_set hε MeasurableSet.univ (fun z : Point d => rho d (ε⁻¹ • z))
    rw [huniv, Measure.restrict_univ] at h1
    rw [h1]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun w => ?_)
    dsimp only
    rw [smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  rw [hsc, ← mul_assoc, mul_assoc (cConst d), ← Real.rpow_natCast ε d, ← Real.rpow_add hε,
    neg_add_cancel, Real.rpow_zero, mul_one, cConst, inv_mul_cancel₀ (integral_rho_pos hd).ne']

private lemma lap_mul {d : ℕ} {a b : Point d → ℝ} (ha : ContDiff ℝ 2 a) (hb : ContDiff ℝ 2 b)
    (x : Point d) :
    lap (fun y => a y * b y) x =
      a x * lap b x + 2 * ⟪gradient a x, gradient b x⟫_ℝ + lap a x * b x := by
  have hterm : ∀ i : Fin d,
      partialDeriv i (partialDeriv i (fun y => a y * b y)) x =
        a x * partialDeriv i (partialDeriv i b) x +
          2 * (partialDeriv i a x * partialDeriv i b x) +
          partialDeriv i (partialDeriv i a) x * b x := fun i => by
    have h1 : partialDeriv i (fun y => a y * b y) =
        fun y => partialDeriv i a y * b y + a y * partialDeriv i b y :=
      funext fun y => partialDeriv_mul_of_mem i
        (ha.differentiable (by simp) y) (hb.differentiable (by simp) y)
    have ha1 : DifferentiableAt ℝ a x := ha.differentiable (by simp) x
    have hb1 : DifferentiableAt ℝ b x := hb.differentiable (by simp) x
    have hpa1 : DifferentiableAt ℝ (partialDeriv i a) x :=
      (contDiff_partialDeriv (n := 1) i ha).differentiable (by simp) x
    have hpb1 : DifferentiableAt ℝ (partialDeriv i b) x :=
      (contDiff_partialDeriv (n := 1) i hb).differentiable (by simp) x
    rw [h1]
    have hadd : partialDeriv i (fun y => partialDeriv i a y * b y + a y * partialDeriv i b y) x =
        partialDeriv i (fun y => partialDeriv i a y * b y) x +
          partialDeriv i (fun y => a y * partialDeriv i b y) x := by
      have hd := ((hpa1.mul hb1).hasFDerivAt.add (ha1.mul hpb1).hasFDerivAt).fderiv
      change (fderiv ℝ (partialDeriv i a * b + a * partialDeriv i b) x) (EuclideanSpace.single i 1) = _
      rw [hd, add_apply]; rfl
    rw [hadd, partialDeriv_mul_of_mem i hpa1 hb1, partialDeriv_mul_of_mem i ha1 hpb1]
    ring
  have hinner : ⟪gradient a x, gradient b x⟫_ℝ = ∑ i : Fin d, partialDeriv i a x * partialDeriv i b x := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [gradient_apply, gradient_apply, RCLike.inner_apply, conj_trivial, mul_comm]
  simp only [lap, hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hinner]

private lemma gradient_lap_eq_zero_of_eventuallyEq_const {d : ℕ} {a : Point d → ℝ} {c : ℝ} {x : Point d}
    (h : a =ᶠ[𝓝 x] fun _ => c) :
    gradient a x = 0 ∧ lap a x = 0 := by
  constructor
  · rw [h.gradient_eq]
    unfold gradient
    rw [fderiv_const_apply]
    simp
  · simp only [lap]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hp : partialDeriv i a =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [eventually_eventuallyEq_nhds.mpr h] with y hy
      simp [partialDeriv, hy.fderiv_eq]
    simp [partialDeriv, hp.fderiv_eq]

private lemma forcingNorm_bump_phiEps_bound {d : ℕ} (hd : 2 ≤ d)
    (χ : ContDiffBump (0 : Point d)) (hrIn : χ.rIn = 1 / 4) :
    ∃ Cf : ℝ, 0 < Cf ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 8 →
      forcingNorm (lap (fun x => χ x * phiEps d ε x)) ≤ Cf := by
  have hχ_cd : ContDiff ℝ ∞ χ := χ.contDiff
  have hχ_2 : ContDiff ℝ 2 χ := hχ_cd.of_le (by
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top)
  have hχ_one : ∀ x ∈ ball (0 : Point d) (1 / 4), χ x = 1 := fun x hx =>
    χ.one_of_mem_closedBall (by rw [hrIn]; exact ball_subset_closedBall hx)
  have hcont_gχ : Continuous (gradient (χ : Point d → ℝ)) := by
    have hfd : Continuous (fun x => fderiv ℝ (χ : Point d → ℝ) x) :=
      (hχ_2.fderiv_right (m := 0) (by norm_num)).continuous
    exact ((InnerProductSpace.toDual ℝ (Point d)).symm.continuous.comp hfd).congr fun x => by
      simp only [Function.comp_apply, ← toDual_gradient, LinearIsometryEquiv.symm_apply_apply]
  have hcont_lχ : Continuous (lap (χ : Point d → ℝ)) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact (contDiff_partialDeriv (n := 0) i (contDiff_partialDeriv (n := 1) i hχ_2)).continuous
  obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : Point d) 1).exists_bound_of_continuousOn hcont_gχ.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_closedBall (0 : Point d) 1).exists_bound_of_continuousOn hcont_lχ.continuousOn
  set B1 : ℝ := max M1 0
  set B2 : ℝ := max M2 0
  set Cphi : ℝ := if d = 2 then cConst 2 * Real.log 16
    else cConst d * (1 / 16 : ℝ) ^ ((2 - (d : ℝ)) / 2)
  set Cgrad : ℝ := if d = 2 then 2 * cConst 2 * 16
    else ((d : ℝ) - 2) * cConst d * (1 / 16 : ℝ) ^ (-(d : ℝ) / 2)
  have hCphi_nn : 0 ≤ Cphi := by
    dsimp [Cphi]; split_ifs
    · exact mul_nonneg (cConst_pos (show 2 ≤ 2 by norm_num)).le (Real.log_nonneg (by norm_num))
    · exact mul_nonneg (cConst_pos hd).le (by positivity)
  have hCgrad_nn : 0 ≤ Cgrad := by
    dsimp [Cgrad]; split_ifs
    · have := cConst_pos (show 2 ≤ 2 by norm_num); positivity
    · have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
      exact mul_nonneg (mul_nonneg (by linarith) (cConst_pos hd).le) (by positivity)
  have hB1 : 0 ≤ B1 := le_max_right _ _
  have hB2 : 0 ≤ B2 := le_max_right _ _
  have hterm_nn : 0 ≤ 2 * B1 * Cgrad + B2 * Cphi := by positivity
  set Cf : ℝ := 1 + (2 * B1 * Cgrad + B2 * Cphi) * (volume : Measure (Point d)).real (unitBall d)
  refine ⟨Cf, by linarith [mul_nonneg hterm_nn (vol_unitBall_pos (d := d)).le], ?_⟩
  intro ε hε hε8
  have hphi2 : ContDiff ℝ 2 (phiEps d ε) := (contDiff_phiEps hε).of_le (by
    change ((2 : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top)
  have hprod2 : ContDiff ℝ 2 (fun x => χ x * phiEps d ε x) := hχ_2.mul hphi2
  have hcont_lap : Continuous (lap (fun x => χ x * phiEps d ε x)) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact (contDiff_partialDeriv (n := 0) i (contDiff_partialDeriv (n := 1) i hprod2)).continuous
  have hint_lap : IntegrableOn (fun x => |lap (fun y => χ y * phiEps d ε y) x|) (unitBall d) volume :=
    (hcont_lap.abs.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Point d) 1)).mono_set
      ball_subset_closedBall
  have hpt : ∀ x ∈ unitBall d,
      |lap (fun y => χ y * phiEps d ε y) x| ≤
        -(lap (phiEps d ε) x) + (2 * B1 * Cgrad + B2 * Cphi) := fun x hx => by
    have hx_norm : ‖x‖ < 1 := by simpa [unitBall, mem_ball] using hx
    have hlap_neg_nonneg : 0 ≤ -(lap (phiEps d ε) x) := by
      rw [lap_phiEps hd hε x, neg_neg]
      exact mul_nonneg (mul_nonneg (cConst_pos hd).le (by positivity)) (rho_pos hd _).le
    rw [lap_mul hχ_2 hphi2 x]
    by_cases hx4 : ‖x‖ < 1 / 4
    · have hnhds : ball (0 : Point d) (1 / 4) ∈ 𝓝 x := isOpen_ball.mem_nhds (by simpa [mem_ball] using hx4)
      have hχ_ev : (χ : Point d → ℝ) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
        Filter.mem_of_superset hnhds fun y hy => hχ_one y hy
      obtain ⟨hgχ0, hlχ0⟩ := gradient_lap_eq_zero_of_eventuallyEq_const hχ_ev
      rw [hχ_one x (by simpa [mem_ball] using hx4), hgχ0, hlχ0]
      simp only [one_mul, inner_zero_left, mul_zero, zero_mul, add_zero]
      rw [abs_of_nonpos (by linarith)]
      linarith
    · push Not at hx4
      have hs_lo : (1 / 16 : ℝ) ≤ ‖x‖ ^ 2 + ε ^ 2 := by nlinarith
      have hs_hi : ‖x‖ ^ 2 + ε ^ 2 ≤ 2 := by nlinarith
      have hχ_le1 : |χ x| ≤ 1 := by
        rw [abs_of_nonneg χ.nonneg]; exact χ.le_one
      have hphi_le : |phiEps d ε x| ≤ Cphi := by
        dsimp [phiEps, Cphi]
        split_ifs with h2
        · have hc2 := cConst_pos (show 2 ≤ 2 by norm_num)
          rw [abs_mul, abs_neg, abs_of_pos hc2]
          refine mul_le_mul_of_nonneg_left ?_ hc2.le
          rw [abs_le]
          constructor
          · have h1 : Real.log (1 / 16 : ℝ) ≤ Real.log (‖x‖ ^ 2 + ε ^ 2) :=
              Real.log_le_log (by norm_num) hs_lo
            have h2' : Real.log (1 / 16 : ℝ) = -Real.log 16 := by
              rw [one_div, Real.log_inv]
            linarith
          · exact (Real.log_le_log (by positivity) hs_hi).trans (Real.log_le_log (by norm_num) (by norm_num))
        · have hc := cConst_pos hd
          have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
          rw [abs_of_pos (mul_pos hc (Real.rpow_pos_of_pos (by positivity) _))]
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_nonpos (by norm_num) hs_lo (by linarith)) hc.le
      have hgrad_le : ‖gradient (phiEps d ε) x‖ ≤ Cgrad := by
        rw [norm_gradient_phiEps hd hε x]
        dsimp [Cgrad]
        split_ifs with h2
        · have hc2 := cConst_pos (show 2 ≤ 2 by norm_num)
          have hinv : (‖x‖ ^ 2 + ε ^ 2)⁻¹ ≤ 16 := by
            rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
          calc 2 * cConst 2 * (‖x‖ ^ 2 + ε ^ 2)⁻¹ * ‖x‖
              ≤ 2 * cConst 2 * 16 * 1 := by
                gcongr
            _ = 2 * cConst 2 * 16 := mul_one _
        · have hc := cConst_pos hd
          have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
          have hrpow : (‖x‖ ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2) ≤ (1 / 16 : ℝ) ^ (-(d : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hs_lo (by linarith)
          calc ((d : ℝ) - 2) * cConst d * (‖x‖ ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2) * ‖x‖
              ≤ ((d : ℝ) - 2) * cConst d * (1 / 16 : ℝ) ^ (-(d : ℝ) / 2) * 1 := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left hrpow (by nlinarith))
                  hx_norm.le (norm_nonneg x)
                  (mul_nonneg (by nlinarith) (Real.rpow_nonneg (by norm_num) _))
            _ = ((d : ℝ) - 2) * cConst d * (1 / 16 : ℝ) ^ (-(d : ℝ) / 2) := mul_one _
      have hgχ_le : ‖gradient (χ : Point d → ℝ) x‖ ≤ B1 :=
        (hM1 x (ball_subset_closedBall hx)).trans (le_max_left _ _)
      have hlχ_le : |lap (χ : Point d → ℝ) x| ≤ B2 :=
        (hM2 x (ball_subset_closedBall hx)).trans (le_max_left _ _)
      have hinner_le : |⟪gradient (χ : Point d → ℝ) x, gradient (phiEps d ε) x⟫_ℝ| ≤ B1 * Cgrad := by
        calc |⟪gradient (χ : Point d → ℝ) x, gradient (phiEps d ε) x⟫_ℝ|
            ≤ ‖gradient (χ : Point d → ℝ) x‖ * ‖gradient (phiEps d ε) x‖ := abs_real_inner_le_norm _ _
          _ ≤ B1 * Cgrad := mul_le_mul hgχ_le hgrad_le (norm_nonneg _) hB1
      calc |χ x * lap (phiEps d ε) x +
              2 * ⟪gradient (χ : Point d → ℝ) x, gradient (phiEps d ε) x⟫_ℝ +
              lap (χ : Point d → ℝ) x * phiEps d ε x|
          ≤ |χ x * lap (phiEps d ε) x| +
              |2 * ⟪gradient (χ : Point d → ℝ) x, gradient (phiEps d ε) x⟫_ℝ| +
              |lap (χ : Point d → ℝ) x * phiEps d ε x| :=
            (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ = |χ x| * (-(lap (phiEps d ε) x)) +
              2 * |⟪gradient (χ : Point d → ℝ) x, gradient (phiEps d ε) x⟫_ℝ| +
              |lap (χ : Point d → ℝ) x| * |phiEps d ε x| := by
            have hlap_le0 : lap (phiEps d ε) x ≤ 0 := by linarith
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
              abs_of_nonpos hlap_le0]
        _ ≤ 1 * (-(lap (phiEps d ε) x)) + 2 * (B1 * Cgrad) + B2 * Cphi := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · exact mul_le_mul_of_nonneg_right hχ_le1 hlap_neg_nonneg
            · linarith
            · exact mul_le_mul hlχ_le hphi_le (abs_nonneg _) hB2
        _ = -(lap (phiEps d ε) x) + (2 * B1 * Cgrad + B2 * Cphi) := by ring
  have hint_rhs1 : IntegrableOn (fun x => -(lap (phiEps d ε) x)) (unitBall d) volume := by
    have hcont : Continuous (fun x => -(lap (phiEps d ε) x)) := by
      have : (fun x => -(lap (phiEps d ε) x)) = fun x => cConst d * ε ^ (-(d : ℝ)) * rho d (ε⁻¹ • x) := by
        ext x; rw [lap_phiEps hd hε x, neg_neg]
      rw [this]
      exact continuous_const.mul ((continuous_rho d).comp (continuous_const_smul ε⁻¹))
    exact (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Point d) 1)).mono_set
      ball_subset_closedBall
  have hint_rhs2 : IntegrableOn (fun _ : Point d => 2 * B1 * Cgrad + B2 * Cphi) (unitBall d) volume :=
    integrableOn_const measure_ball_lt_top.ne
  have hlap_full_int : Integrable (fun x : Point d => -(lap (phiEps d ε) x)) volume := by
    have hrew : (fun x : Point d => -(lap (phiEps d ε) x)) =
        fun x => cConst d * ε ^ (-(d : ℝ)) * rho d (ε⁻¹ • x) := by
      ext x; rw [lap_phiEps hd hε x, neg_neg]
    rw [hrew]
    have hcomp : Integrable (fun x : Point d => rho d (ε⁻¹ • x)) volume :=
      (integrable_rho hd).comp_smul (inv_ne_zero hε.ne')
    exact hcomp.const_mul _
  calc forcingNorm (lap (fun y => χ y * phiEps d ε y))
      ≤ ∫ x in unitBall d, (-(lap (phiEps d ε) x) + (2 * B1 * Cgrad + B2 * Cphi)) :=
        setIntegral_mono_on hint_lap (hint_rhs1.add hint_rhs2) (measurableSet_unitBall d) hpt
    _ = (∫ x in unitBall d, -(lap (phiEps d ε) x)) +
          ∫ _ in unitBall d, (2 * B1 * Cgrad + B2 * Cphi) :=
        integral_add hint_rhs1 hint_rhs2
    _ ≤ (∫ x : Point d, -(lap (phiEps d ε) x)) +
          (2 * B1 * Cgrad + B2 * Cphi) * (volume : Measure (Point d)).real (unitBall d) := by
        rw [setIntegral_const, smul_eq_mul, mul_comm ((volume : Measure (Point d)).real _)]
        refine add_le_add (setIntegral_le_integral hlap_full_int (ae_of_all _ fun x => by
          dsimp only
          rw [lap_phiEps hd hε x, neg_neg]
          exact mul_nonneg (mul_nonneg (cConst_pos hd).le (by positivity)) (rho_pos hd _).le)) le_rfl
    _ = Cf := by rw [integral_neg_lap_phiEps hd hε]

/-- Part 2 of `main`: failure of the strong critical `L^{d/(d-1)}` gradient bound for `d ≥ 2`. -/
private lemma fail_strong_gradient {d : ℕ} (hd : 2 ≤ d) {M : ℝ} (hM : 0 < M) :
    ∃ (u f : Point d → ℝ) (g : Point d → Point d),
      testFunction u ∧ dirichletSolution u f g ∧
      ENNReal.ofReal (M * forcingNorm f) <
        eLpNorm g (ENNReal.ofReal ((d : ℝ) / ((d : ℝ) - 1)))
          (volume.restrict (innerBall d)) := by
  let χ : ContDiffBump (0 : Point d) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  have hχ_cd : ContDiff ℝ ∞ χ := χ.contDiff
  have hχ_sub : tsupport (χ : Point d → ℝ) ⊆ closedBall (0 : Point d) (1 / 2) := by
    simpa [χ] using χ.tsupport_eq.subset
  have hχ_one : ∀ x ∈ ball (0 : Point d) (1 / 4), χ x = 1 := fun x hx =>
    χ.one_of_mem_closedBall (ball_subset_closedBall hx)
  obtain ⟨Cf, hCf_pos, hforcing_le⟩ := forcingNorm_bump_phiEps_bound hd χ rfl
  -- Lower bound on `eLpNorm` for `ε = 1/4 * 2^(-N)` (`N ≥ 1`)
  set p : ℝ := (d : ℝ) / ((d : ℝ) - 1)
  have hd_gt1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (show 1 < d by omega)
  have hp_pos : 0 < p := div_pos (by linarith) (by linarith)
  set cLow : ℝ := if d = 2 then cConst 2
    else ((d : ℝ) - 2) * cConst d * (2 : ℝ) ^ (-(d : ℝ) / 2)
  have hcLow_pos : 0 < cLow := by
    dsimp [cLow]; split_ifs with h2
    · exact cConst_pos (show 2 ≤ 2 by norm_num)
    · have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
      exact mul_pos (mul_pos (by linarith) (cConst_pos hd)) (by positivity)
  have h1m_pos : 0 < 1 - (2 : ℝ) ^ (-(d : ℤ)) := by
    have : (2 : ℝ) ^ (-(d : ℤ)) < 1 := by
      rw [show (1 : ℝ) = (2 : ℝ) ^ (0 : ℤ) by simp]
      exact zpow_lt_zpow_right₀ (by norm_num) (by omega)
    linarith
  set Klow : ℝ := cLow ^ p * (1 - (2 : ℝ) ^ (-(d : ℤ))) * (volume : Measure (Point d)).real (unitBall d)
  have hKlow_pos : 0 < Klow :=
    mul_pos (mul_pos (Real.rpow_pos_of_pos hcLow_pos p) h1m_pos) vol_unitBall_pos
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((M * Cf) ^ p / Klow + 1)
  have hN_ge1 : 1 ≤ N := by
    have hpos : (0 : ℝ) < (M * Cf) ^ p / Klow + 1 := by positivity
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (by linarith [show 0 ≤ (M * Cf) ^ p / Klow by positivity]) hN_gt
    exact_mod_cast this.le
  set ε : ℝ := 1 / 4 * (2 : ℝ) ^ (-(N : ℤ))
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  have hε_le8 : ε ≤ 1 / 8 := by
    dsimp [ε]
    have h2N : (2 : ℝ) ^ (-(N : ℤ)) ≤ (2 : ℝ) ^ (-(1 : ℤ)) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_neg_one] at h2N
    linarith
  let u : Point d → ℝ := fun x => χ x * phiEps d ε x
  have hu_test : testFunction u := by
    have hu_cd : ContDiff ℝ ∞ u := hχ_cd.mul (contDiff_phiEps hε_pos)
    have hu_sub : tsupport u ⊆ closedBall (0 : Point d) (1 / 2) :=
      (show tsupport ((χ : Point d → ℝ) * phiEps d ε) ⊆ tsupport (χ : Point d → ℝ) from
        tsupport_mul_subset_left).trans hχ_sub
    exact ⟨hu_cd, (isCompact_closedBall (0 : Point d) (1 / 2)).of_isClosed_subset isClosed_closure hu_sub,
      hu_sub.trans (closedBall_subset_ball (by norm_num))⟩
  refine ⟨u, lap u, gradient u, hu_test, testFunction_dirichletSolution_self hu_test, ?_⟩
  have hf_le : forcingNorm (lap u) ≤ Cf := hforcing_le ε hε_pos hε_le8
  have hMf_lt : (M * forcingNorm (lap u)) ^ p < (N : ℝ) * Klow := by
    have hMf_le : M * forcingNorm (lap u) ≤ M * Cf := mul_le_mul_of_nonneg_left hf_le hM.le
    have hMf_nn : 0 ≤ M * forcingNorm (lap u) := mul_nonneg hM.le (integral_nonneg fun _ => abs_nonneg _)
    have h1 : (M * forcingNorm (lap u)) ^ p ≤ (M * Cf) ^ p :=
      Real.rpow_le_rpow hMf_nn hMf_le hp_pos.le
    have h2 : (M * Cf) ^ p < (N : ℝ) * Klow := by
      have hdiv : (M * Cf) ^ p / Klow < (N : ℝ) := by linarith
      exact (div_lt_iff₀ hKlow_pos).mp hdiv
    linarith
  -- Compute lower bound on `eLpNorm (gradient u) (ENNReal.ofReal p) (volume.restrict (innerBall d))`
  have hp_enn_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hp_enn_netop : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_enn_ne0 hp_enn_netop, ENNReal.toReal_ofReal hp_pos.le]
  let Ann : Set (Point d) := ball (0 : Point d) (1 / 4) \ ball (0 : Point d) ε
  have hAnn_sub : Ann ⊆ innerBall d :=
    sdiff_subset.trans (ball_subset_ball (by norm_num))
  have hgrad_low : ∀ x ∈ Ann,
      ENNReal.ofReal (cLow ^ p * ‖x‖ ^ (-(d : ℝ))) ≤ ‖gradient u x‖ₑ ^ p := fun x hx => by
    have hx4 : x ∈ ball (0 : Point d) (1 / 4) := hx.1
    have hx_ge : ε ≤ ‖x‖ := by
      have h2 := hx.2
      simp only [mem_ball, dist_zero_right, not_lt] at h2
      exact h2
    have hnx_pos : 0 < ‖x‖ := lt_of_lt_of_le hε_pos hx_ge
    have hu_ev : u =ᶠ[𝓝 x] phiEps d ε := by
      filter_upwards [isOpen_ball.mem_nhds hx4] with y hy
      simp [u, hχ_one y hy]
    rw [hu_ev.gradient_eq, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le]
    apply ENNReal.ofReal_le_ofReal
    have hnorm_ge : cLow * ‖x‖ ^ (1 - (d : ℝ)) ≤ ‖gradient (phiEps d ε) x‖ := by
      rw [norm_gradient_phiEps hd hε_pos x]
      have hsq_le : ‖x‖ ^ 2 + ε ^ 2 ≤ 2 * ‖x‖ ^ 2 := by nlinarith
      dsimp [cLow]
      split_ifs with h2
      · subst h2
        have hc2 := cConst_pos (show 2 ≤ 2 by norm_num)
        have hinv : (2 * ‖x‖ ^ 2)⁻¹ ≤ (‖x‖ ^ 2 + ε ^ 2)⁻¹ :=
          inv_anti₀ (by positivity) hsq_le
        have hpow : ‖x‖ ^ (1 - (2 : ℕ) : ℝ) = ‖x‖⁻¹ := by
          rw [show (1 - (2 : ℕ) : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
        rw [hpow]
        calc cConst 2 * ‖x‖⁻¹ = 2 * cConst 2 * (2 * ‖x‖ ^ 2)⁻¹ * ‖x‖ := by
              have : ‖x‖ ≠ 0 := hnx_pos.ne'; field_simp
          _ ≤ 2 * cConst 2 * (‖x‖ ^ 2 + ε ^ 2)⁻¹ * ‖x‖ := by gcongr
      · have hc := cConst_pos hd
        have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
        have hrpow : (2 * ‖x‖ ^ 2) ^ (-(d : ℝ) / 2) ≤ (‖x‖ ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hsq_le (by linarith)
        have hsplit : (2 * ‖x‖ ^ 2) ^ (-(d : ℝ) / 2) * ‖x‖ =
            (2 : ℝ) ^ (-(d : ℝ) / 2) * ‖x‖ ^ (1 - (d : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) (sq_nonneg _), mul_assoc]
          congr 1
          rw [← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hnx_pos.le, ← Real.rpow_add_one hnx_pos.ne']
          congr 1; push_cast; ring
        calc ((d : ℝ) - 2) * cConst d * (2 : ℝ) ^ (-(d : ℝ) / 2) * ‖x‖ ^ (1 - (d : ℝ))
            = ((d : ℝ) - 2) * cConst d * ((2 * ‖x‖ ^ 2) ^ (-(d : ℝ) / 2) * ‖x‖) := by
              rw [hsplit]; ring
          _ = ((d : ℝ) - 2) * cConst d * (2 * ‖x‖ ^ 2) ^ (-(d : ℝ) / 2) * ‖x‖ := by ring
          _ ≤ ((d : ℝ) - 2) * cConst d * (‖x‖ ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2) * ‖x‖ := by
              refine mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hrpow (by nlinarith)) (norm_nonneg x)
    have hpow_eq : (cLow * ‖x‖ ^ (1 - (d : ℝ))) ^ p = cLow ^ p * ‖x‖ ^ (-(d : ℝ)) := by
      rw [Real.mul_rpow hcLow_pos.le (Real.rpow_nonneg hnx_pos.le _), ← Real.rpow_mul hnx_pos.le]
      congr 2
      have hne : (d : ℝ) - 1 ≠ 0 := by linarith
      dsimp [p]; field_simp; ring
    rw [← hpow_eq]
    exact Real.rpow_le_rpow (by positivity) hnorm_ge hp_pos.le
  have hlint_ge : ENNReal.ofReal ((N : ℝ) * Klow) ≤
      ∫⁻ x in innerBall d, ‖gradient u x‖ₑ ^ p := by
    calc ENNReal.ofReal ((N : ℝ) * Klow)
        = ENNReal.ofReal (cLow ^ p) *
            ENNReal.ofReal ((N : ℝ) * (1 - (2 : ℝ) ^ (-(d : ℤ))) * (volume : Measure (Point d)).real (unitBall d)) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hcLow_pos.le _)]
          congr 1; dsimp [Klow]; ring
      _ ≤ ENNReal.ofReal (cLow ^ p) *
            ∫⁻ x in Ann, ENNReal.ofReal (‖x‖ ^ (-(d : ℝ))) := by
          gcongr
          exact lintegral_annulus_crit_ge (by omega) N
      _ = ∫⁻ x in Ann, ENNReal.ofReal (cLow ^ p * ‖x‖ ^ (-(d : ℝ))) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet) fun x _ => ?_
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hcLow_pos.le _)]
      _ ≤ ∫⁻ x in Ann, ‖gradient u x‖ₑ ^ p := by
          have hgrad_u_cont : Continuous (gradient u) := by
            have hu1 : ContDiff ℝ 1 u := hu_test.1.of_le (WithTop.coe_le_coe.mpr le_top)
            have hfd : Continuous (fun x => fderiv ℝ u x) := (hu1.fderiv_right (m := 0) (by norm_num)).continuous
            exact ((InnerProductSpace.toDual ℝ (Point d)).symm.continuous.comp hfd).congr fun x => by
              simp only [Function.comp_apply, ← toDual_gradient, LinearIsometryEquiv.symm_apply_apply]
          exact setLIntegral_mono_ae (hgrad_u_cont.enorm.aemeasurable.pow_const p)
            (ae_of_all _ fun x hx => hgrad_low x hx)
      _ ≤ ∫⁻ x in innerBall d, ‖gradient u x‖ₑ ^ p :=
          lintegral_mono_set hAnn_sub
  have hMf_nn : 0 ≤ M * forcingNorm (lap u) := mul_nonneg hM.le (integral_nonneg fun _ => abs_nonneg _)
  calc ENNReal.ofReal (M * forcingNorm (lap u))
      = (ENNReal.ofReal ((M * forcingNorm (lap u)) ^ p)) ^ (1 / p) := by
        rw [← ENNReal.ofReal_rpow_of_nonneg hMf_nn hp_pos.le, ← ENNReal.rpow_mul,
          mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
    _ < (ENNReal.ofReal ((N : ℝ) * Klow)) ^ (1 / p) := by
        refine ENNReal.rpow_lt_rpow ?_ (one_div_pos.mpr hp_pos)
        exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (by positivity) hKlow_pos)).mpr hMf_lt
    _ ≤ (∫⁻ x in innerBall d, ‖gradient u x‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hlint_ge (one_div_nonneg.mpr hp_pos.le)

/-! ### Module 4: Smooth unit-ball cutoffs, regularized Green kernel `greenEps`, and representation for `d ≥ 2` -/

/-- A fixed smooth step function `σ : ℝ → ℝ` with `σ = 0` on `(-∞, 1]`, `σ = 1` on `[2, ∞)`. -/
private def stepBump : ContDiffBump (3 / 2 : ℝ) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

private def smoothStep (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, stepBump.normed volume s

private lemma contDiff_smoothStep : ContDiff ℝ ∞ smoothStep :=
  contDiff_intervalIntegral_left stepBump.contDiff_normed

private lemma hasDerivAt_smoothStep (t : ℝ) :
    HasDerivAt smoothStep (stepBump.normed volume t) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((stepBump.contDiff_normed (n := 0)).continuous.intervalIntegrable 0 t)
    ((stepBump.contDiff_normed (n := 0)).continuous.stronglyMeasurableAtFilter _ _)
    (stepBump.contDiff_normed (n := 0)).continuous.continuousAt

private lemma stepBump_zero_of_notMem {s : ℝ} (hs : s ∉ Ioo (1 : ℝ) 2) :
    stepBump.normed volume s = 0 := by
  by_contra hne
  have hmem : s ∈ ball (3 / 2 : ℝ) stepBump.rOut := by
    rwa [← stepBump.support_normed_eq (μ := volume)]
  simp only [stepBump, mem_ball, Real.dist_eq, abs_lt] at hmem
  exact hs ⟨by linarith, by linarith⟩

private lemma smoothStep_eq_zero {t : ℝ} (ht : t ≤ 1) : smoothStep t = 0 := by
  dsimp [smoothStep]
  have hcongr : (∫ s in (0 : ℝ)..t, stepBump.normed volume s) = ∫ _ in (0 : ℝ)..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs => stepBump_zero_of_notMem fun hmem => ?_
    rw [Set.mem_uIcc] at hs
    rcases hs with ⟨_, hst⟩ | ⟨hst, _⟩ <;> linarith [hmem.1]
  rw [hcongr, intervalIntegral.integral_zero]

private lemma smoothStep_eq_one {t : ℝ} (ht : 2 ≤ t) : smoothStep t = 1 := by
  have h1 : (∫ s in (0 : ℝ)..t, stepBump.normed volume s) =
      ∫ s : ℝ, stepBump.normed volume s := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_
    refine stepBump_zero_of_notMem fun hmem => hs ?_
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  dsimp [smoothStep]
  rw [h1, stepBump.integral_normed]

private lemma smoothStep_nonneg (t : ℝ) : 0 ≤ smoothStep t := by
  by_cases ht : t ≤ 0
  · rw [smoothStep_eq_zero (by linarith)]
  · push Not at ht
    dsimp [smoothStep]
    exact intervalIntegral.integral_nonneg ht.le fun s _ => stepBump.nonneg_normed s

private lemma smoothStep_le_one (t : ℝ) : smoothStep t ≤ 1 := by
  by_cases ht : t ≤ 1
  · rw [smoothStep_eq_zero ht]; norm_num
  · push Not at ht
    have h0 : 0 ≤ t := by linarith
    calc smoothStep t = ∫ s in Ioc (0 : ℝ) t, stepBump.normed volume s := by
          dsimp [smoothStep]; rw [intervalIntegral.integral_of_le h0]
      _ ≤ ∫ s : ℝ, stepBump.normed volume s :=
          setIntegral_le_integral ((stepBump.contDiff_normed (n := 0)).continuous.integrable_of_hasCompactSupport
            (stepBump.hasCompactSupport_normed)) (ae_of_all _ fun s => stepBump.nonneg_normed s)
      _ = 1 := stepBump.integral_normed

private def radialCutoff (d : ℕ) (k : ℕ) (y : Point d) : ℝ :=
  smoothStep ((k : ℝ) * (1 - ‖y‖ ^ 2))

private lemma testFunction_radialCutoff {d : ℕ} {k : ℕ} (hk : 2 ≤ k) :
    testFunction (radialCutoff d k) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hsq_cd : ContDiff ℝ ∞ (fun y : Point d => (k : ℝ) * (1 - ‖y‖ ^ 2)) := by
    have heq : (fun y : Point d => ‖y‖ ^ 2) = fun y => ⟪y, y⟫_ℝ :=
      funext fun y => (real_inner_self_eq_norm_sq y).symm
    have h1 : ContDiff ℝ ∞ (fun y : Point d => ‖y‖ ^ 2) := by
      rw [heq]; exact contDiff_id.inner ℝ contDiff_id
    exact contDiff_const.mul (contDiff_const.sub h1)
  have hcd : ContDiff ℝ ∞ (radialCutoff d k) := contDiff_smoothStep.comp hsq_cd
  set R : ℝ := Real.sqrt (1 - 1 / (k : ℝ))
  have hR_lt1 : R < 1 := by
    have h1 : 1 - 1 / (k : ℝ) < 1 := by linarith [show (0 : ℝ) < 1 / (k : ℝ) by positivity]
    calc R = Real.sqrt (1 - 1 / (k : ℝ)) := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt (by
          have : (1 : ℝ) / (k : ℝ) ≤ 1 := by
            rw [div_le_one hk_pos]; exact_mod_cast (show 1 ≤ k by omega)
          linarith) h1
      _ = 1 := Real.sqrt_one
  have hsub : tsupport (radialCutoff d k) ⊆ closedBall (0 : Point d) R := by
    refine closure_minimal (fun y hy => ?_) isClosed_closedBall
    by_contra hnot
    simp only [mem_closedBall, dist_zero_right, not_le] at hnot
    have hsq_ge : 1 - 1 / (k : ℝ) ≤ ‖y‖ ^ 2 := by
      have hnn : 0 ≤ 1 - 1 / (k : ℝ) := by
        have : (1 : ℝ) / (k : ℝ) ≤ 1 := by
          rw [div_le_one hk_pos]; exact_mod_cast (show 1 ≤ k by omega)
        linarith
      calc 1 - 1 / (k : ℝ) = R ^ 2 := (Real.sq_sqrt hnn).symm
        _ ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hnot.le 2
    have harg : (k : ℝ) * (1 - ‖y‖ ^ 2) ≤ 1 := by
      have h1 : 1 - ‖y‖ ^ 2 ≤ 1 / (k : ℝ) := by linarith
      calc (k : ℝ) * (1 - ‖y‖ ^ 2) ≤ (k : ℝ) * (1 / (k : ℝ)) := mul_le_mul_of_nonneg_left h1 hk_pos.le
        _ = 1 := by field_simp
    exact hy (smoothStep_eq_zero harg)
  exact ⟨hcd, (isCompact_closedBall (0 : Point d) R).of_isClosed_subset isClosed_closure hsub,
    hsub.trans (closedBall_subset_ball hR_lt1)⟩

private lemma fderiv_radialCutoff {d : ℕ} (k : ℕ) (y v : Point d) :
    fderiv ℝ (radialCutoff d k) y v =
      -(2 * (k : ℝ)) * stepBump.normed volume ((k : ℝ) * (1 - ‖y‖ ^ 2)) * ⟪y, v⟫_ℝ := by
  have hinner : HasFDerivAt (fun x : Point d => (k : ℝ) * (1 - ‖x‖ ^ 2))
      ((k : ℝ) • -((2 : ℝ) • InnerProductSpace.toDual ℝ (Point d) y)) y := by
    have h1 := hasFDerivAt_norm_sq_add (0 : ℝ) y
    have h2 : HasFDerivAt (fun x : Point d => ‖x‖ ^ 2)
        ((2 : ℝ) • InnerProductSpace.toDual ℝ (Point d) y) y := by
      simpa using h1
    exact (h2.const_sub (1 : ℝ)).const_mul (k : ℝ)
  have hcomp := (hasDerivAt_smoothStep ((k : ℝ) * (1 - ‖y‖ ^ 2))).comp_hasFDerivAt y hinner
  change (fderiv ℝ (smoothStep ∘ fun x => (k : ℝ) * (1 - ‖x‖ ^ 2)) y) v = _
  rw [hcomp.fderiv]
  simp only [smul_apply, neg_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul]
  ring

/-- Reflected distance square `Q(x, y) = ‖x‖^2 ‖y‖^2 - 2⟪x, y⟫ + 1`. -/
private def refQ {d : ℕ} (x y : Point d) : ℝ :=
  ‖x‖ ^ 2 * ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + 1

private lemma refQ_symm {d : ℕ} (x y : Point d) : refQ x y = refQ y x := by
  simp only [refQ, real_inner_comm x y]; ring

private lemma refQ_eq_norm_sub_sq_add {d : ℕ} (x y : Point d) :
    refQ x y = ‖x - y‖ ^ 2 + (1 - ‖x‖ ^ 2) * (1 - ‖y‖ ^ 2) := by
  rw [norm_sub_sq_real]; simp only [refQ]; ring

private lemma refQ_ge_sq {d : ℕ} (x y : Point d) :
    (1 - ‖x‖ * ‖y‖) ^ 2 ≤ refQ x y := by
  have hin : ⟪x, y⟫_ℝ ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  dsimp [refQ]; nlinarith

private lemma refQ_bounds {d : ℕ} {x y : Point d} (hx : x ∈ innerBall d) (hy : ‖y‖ ≤ 1) :
    1 / 4 ≤ refQ x y ∧ refQ x y ≤ 4 ∧ ‖x - y‖ ^ 2 ≤ refQ x y := by
  have hx_lt : ‖x‖ < 1 / 2 := by simpa [innerBall, mem_ball] using hx
  have h1 : 1 / 2 ≤ 1 - ‖x‖ * ‖y‖ := by nlinarith [norm_nonneg x, norm_nonneg y]
  have hlow : 1 / 4 ≤ refQ x y := by
    calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
      _ ≤ (1 - ‖x‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
      _ ≤ refQ x y := refQ_ge_sq x y
  have hhi : refQ x y ≤ 4 := by
    have hin : -(‖x‖ * ‖y‖) ≤ ⟪x, y⟫_ℝ := (abs_le.mp (abs_real_inner_le_norm x y)).1
    have hxy : ‖x‖ * ‖y‖ ≤ 1 / 2 := by nlinarith [norm_nonneg x, norm_nonneg y]
    have hsq : ‖x‖ ^ 2 * ‖y‖ ^ 2 ≤ 1 / 4 := by
      have hnn : 0 ≤ ‖x‖ * ‖y‖ := mul_nonneg (norm_nonneg x) (norm_nonneg y)
      calc ‖x‖ ^ 2 * ‖y‖ ^ 2 = (‖x‖ * ‖y‖) ^ 2 := by ring
        _ ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hnn hxy 2
        _ = 1 / 4 := by norm_num
    dsimp [refQ]; linarith
  have hge_sub : ‖x - y‖ ^ 2 ≤ refQ x y := by
    rw [refQ_eq_norm_sub_sq_add]
    have h1x : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have h1y : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
    nlinarith
  exact ⟨hlow, hhi, hge_sub⟩

private lemma refQ_pos_of_mem {d : ℕ} {x y : Point d} (hx : x ∈ innerBall d) (hy : ‖y‖ < 3 / 2) :
    1 / 16 ≤ refQ x y := by
  have hx_lt : ‖x‖ < 1 / 2 := by simpa [innerBall, mem_ball] using hx
  have h1 : 1 / 4 ≤ 1 - ‖x‖ * ‖y‖ := by nlinarith [norm_nonneg x, norm_nonneg y]
  calc (1 / 16 : ℝ) = (1 / 4) ^ 2 := by norm_num
    _ ≤ (1 - ‖x‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
    _ ≤ refQ x y := refQ_ge_sq x y

private lemma hasFDerivAt_refQ_right {d : ℕ} (x y : Point d) :
    HasFDerivAt (fun z : Point d => refQ x z)
      ((2 * ‖x‖ ^ 2) • InnerProductSpace.toDual ℝ (Point d) y -
        (2 : ℝ) • InnerProductSpace.toDual ℝ (Point d) x) y := by
  have h1 : HasFDerivAt (fun z : Point d => ‖x‖ ^ 2 * ‖z‖ ^ 2)
      ((2 * ‖x‖ ^ 2) • InnerProductSpace.toDual ℝ (Point d) y) y := by
    have hn : HasFDerivAt (fun z : Point d => ‖z‖ ^ 2)
        ((2 : ℝ) • InnerProductSpace.toDual ℝ (Point d) y) y := by
      simpa using hasFDerivAt_norm_sq_add (0 : ℝ) y
    have hm := hn.const_mul (‖x‖ ^ 2)
    have heq : (‖x‖ ^ 2) • ((2 : ℝ) • InnerProductSpace.toDual ℝ (Point d) y) =
        (2 * ‖x‖ ^ 2) • InnerProductSpace.toDual ℝ (Point d) y := by
      rw [smul_smul]; ring_nf
    exact heq ▸ hm
  have h2 : HasFDerivAt (fun z : Point d => 2 * ⟪x, z⟫_ℝ)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (Point d) x) y := by
    have hi : HasFDerivAt (fun z : Point d => ⟪x, z⟫_ℝ)
        (InnerProductSpace.toDual ℝ (Point d) x) y :=
      (InnerProductSpace.toDual ℝ (Point d) x).hasFDerivAt
    exact hi.const_mul (2 : ℝ)
  simpa [refQ] using (h1.sub h2).add_const (1 : ℝ)

/-- Regularized reflected kernel `H_{d,ε}(x, y) = h(Q(x, y) + ε^2)` matching `phiEps d ε (x - y)` on `∂B_1`. -/
private def refHEps (d : ℕ) (ε : ℝ) (x y : Point d) : ℝ :=
  if d = 2 then -(cConst 2) * Real.log (refQ x y + ε ^ 2)
  else cConst d * (refQ x y + ε ^ 2) ^ ((2 - (d : ℝ)) / 2)

private def greenEps (d : ℕ) (ε : ℝ) (x y : Point d) : ℝ :=
  phiEps d ε (x - y) - refHEps d ε x y

private def phiSing (d : ℕ) (z : Point d) : ℝ :=
  if d = 2 then -(cConst 2) * Real.log (‖z‖ ^ 2)
  else cConst d * ‖z‖ ^ (2 - (d : ℝ))

private def refHSing (d : ℕ) (x y : Point d) : ℝ :=
  if d = 2 then -(cConst 2) * Real.log (refQ x y)
  else cConst d * (refQ x y) ^ ((2 - (d : ℝ)) / 2)

private def greenSing (d : ℕ) (x y : Point d) : ℝ :=
  phiSing d (x - y) - refHSing d x y

private def gradPhiSing (d : ℕ) (z : Point d) : Point d :=
  (if d = 2 then -(2 * cConst 2) * (‖z‖ ^ 2)⁻¹
   else -((d : ℝ) - 2) * cConst d * ‖z‖ ^ (-(d : ℝ))) • z

private def gradXRefHSing (d : ℕ) (x y : Point d) : Point d :=
  (if d = 2 then -(2 * cConst 2) * (refQ x y)⁻¹
   else -((d : ℝ) - 2) * cConst d * (refQ x y) ^ (-(d : ℝ) / 2)) • (‖y‖ ^ 2 • x - y)

private def gradXGreenSing (d : ℕ) (x y : Point d) : Point d :=
  gradPhiSing d (x - y) - gradXRefHSing d x y

private lemma greenEps_symm {d : ℕ} (ε : ℝ) (x y : Point d) :
    greenEps d ε x y = greenEps d ε y x := by
  simp only [greenEps, phiEps, refHEps, norm_sub_rev, refQ_symm]

private lemma greenSing_symm {d : ℕ} (x y : Point d) :
    greenSing d x y = greenSing d y x := by
  simp only [greenSing, phiSing, refHSing, norm_sub_rev, refQ_symm]

private lemma contDiffOn_refQ_prod {d : ℕ} :
    ContDiff ℝ ∞ (fun p : Point d × Point d => refQ p.1 p.2) := by
  have h1 : ContDiff ℝ ∞ (fun p : Point d × Point d => ‖p.1‖ ^ 2) := by
    have heq : (fun p : Point d × Point d => ‖p.1‖ ^ 2) = fun p => ⟪p.1, p.1⟫_ℝ :=
      funext fun p => (real_inner_self_eq_norm_sq p.1).symm
    rw [heq]; exact contDiff_fst.inner ℝ contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : Point d × Point d => ‖p.2‖ ^ 2) := by
    have heq : (fun p : Point d × Point d => ‖p.2‖ ^ 2) = fun p => ⟪p.2, p.2⟫_ℝ :=
      funext fun p => (real_inner_self_eq_norm_sq p.2).symm
    rw [heq]; exact contDiff_snd.inner ℝ contDiff_snd
  have h3 : ContDiff ℝ ∞ (fun p : Point d × Point d => ⟪p.1, p.2⟫_ℝ) :=
    contDiff_fst.inner ℝ contDiff_snd
  exact ((h1.mul h2).sub (contDiff_const.mul h3)).add contDiff_const

private lemma contDiffOn_refHEps_right {d : ℕ} {ε : ℝ} {x : Point d} (hx : x ∈ innerBall d) :
    ContDiffOn ℝ ∞ (fun y : Point d => refHEps d ε x y) (ball (0 : Point d) (3 / 2)) := by
  have hQ_cd : ContDiff ℝ ∞ (fun y : Point d => refQ x y + ε ^ 2) :=
    (contDiffOn_refQ_prod.comp (contDiff_const.prodMk contDiff_id)).add contDiff_const
  have hQ_ne : ∀ y ∈ ball (0 : Point d) (3 / 2), refQ x y + ε ^ 2 ≠ 0 := fun y hy => by
    have hlow := refQ_pos_of_mem hx (by simpa [mem_ball] using hy)
    linarith [sq_nonneg ε]
  unfold refHEps
  split_ifs
  · exact contDiffOn_const.mul (hQ_cd.contDiffOn.log hQ_ne)
  · exact contDiffOn_const.mul (hQ_cd.contDiffOn.rpow_const_of_ne hQ_ne)

private lemma partialDeriv_refQ_comp {d : ℕ} {h h' : ℝ → ℝ} {ε : ℝ} {x y : Point d}
    (hs : 0 < refQ x y + ε ^ 2) (hh : ∀ t > 0, HasDerivAt h (h' t) t) (i : Fin d) :
    partialDeriv i (fun z : Point d => h (refQ x z + ε ^ 2)) y =
      2 * h' (refQ x y + ε ^ 2) * (‖x‖ ^ 2 * y i - x i) := by
  have hfd := (hh _ hs).comp_hasFDerivAt y ((hasFDerivAt_refQ_right x y).add_const (ε ^ 2))
  rw [partialDeriv]
  change (fderiv ℝ (h ∘ fun z => refQ x z + ε ^ 2) y) (EuclideanSpace.single i 1) = _
  rw [hfd.fderiv]
  simp only [smul_apply, sub_apply, InnerProductSpace.toDual_apply_apply, smul_eq_mul,
    EuclideanSpace.inner_single_right, conj_trivial]
  ring

private lemma lap_refQ_comp {d : ℕ} {h h' h'' : ℝ → ℝ} {ε : ℝ} {x y : Point d}
    (hx : x ∈ innerBall d) (hy : y ∈ ball (0 : Point d) (3 / 2))
    (hh : ∀ t > 0, HasDerivAt h (h' t) t)
    (hh' : ∀ t > 0, HasDerivAt h' (h'' t) t) :
    lap (fun z : Point d => h (refQ x z + ε ^ 2)) y =
      2 * (d : ℝ) * ‖x‖ ^ 2 * h' (refQ x y + ε ^ 2) +
        4 * ‖x‖ ^ 2 * refQ x y * h'' (refQ x y + ε ^ 2) := by
  have hs_of : ∀ z ∈ ball (0 : Point d) (3 / 2), 0 < refQ x z + ε ^ 2 := fun z hz => by
    have := refQ_pos_of_mem hx (by simpa [mem_ball] using hz)
    linarith [sq_nonneg ε]
  have hs : 0 < refQ x y + ε ^ 2 := hs_of y hy
  have hterm : ∀ i : Fin d,
      partialDeriv i (partialDeriv i (fun z : Point d => h (refQ x z + ε ^ 2))) y =
        2 * ‖x‖ ^ 2 * h' (refQ x y + ε ^ 2) +
          4 * h'' (refQ x y + ε ^ 2) * (‖x‖ ^ 2 * y i - x i) ^ 2 := fun i => by
    have hpd_ev : partialDeriv i (fun z : Point d => h (refQ x z + ε ^ 2)) =ᶠ[𝓝 y]
        fun z => 2 * h' (refQ x z + ε ^ 2) * (‖x‖ ^ 2 * z i - x i) := by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact partialDeriv_refQ_comp (hs_of z hz) hh i
    have h1 := ((hh' _ hs).comp_hasFDerivAt y ((hasFDerivAt_refQ_right x y).add_const (ε ^ 2))).const_mul (2 : ℝ)
    let proj : Point d →L[ℝ] ℝ := EuclideanSpace.proj i
    have h2 : HasFDerivAt (fun z : Point d => ‖x‖ ^ 2 * proj z - x i) ((‖x‖ ^ 2) • proj) y :=
      (proj.hasFDerivAt.const_mul (‖x‖ ^ 2)).sub_const (x i)
    have hmul := h1.mul h2
    rw [partialDeriv, hpd_ev.fderiv_eq]
    change (fderiv ℝ ((fun z => 2 * (h' ∘ fun w => refQ x w + ε ^ 2) z) *
      fun z => ‖x‖ ^ 2 * proj z - x i) y) (EuclideanSpace.single i 1) = _
    rw [hmul.fderiv]
    have hp1 : proj (EuclideanSpace.single i (1 : ℝ)) = 1 := by
      show (EuclideanSpace.single i (1 : ℝ)) i = 1; simp
    have hp2 : proj y = y i := rfl
    simp only [add_apply, sub_apply, smul_apply, InnerProductSpace.toDual_apply_apply,
      smul_eq_mul, EuclideanSpace.inner_single_right, conj_trivial, Function.comp_apply, hp1, hp2]
    ring
  have hsum_sq : ∑ i : Fin d, (‖x‖ ^ 2 * y i - x i) ^ 2 = ‖x‖ ^ 2 * refQ x y := by
    have h1 : ∀ i : Fin d, (‖x‖ ^ 2 * y i - x i) ^ 2 =
        ‖x‖ ^ 4 * (y i) ^ 2 - 2 * ‖x‖ ^ 2 * (x i * y i) + (x i) ^ 2 := fun i => by ring
    simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hnx : ∑ i : Fin d, (x i) ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
    have hny : ∑ i : Fin d, (y i) ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
    have hin : ∑ i : Fin d, x i * y i = ⟪x, y⟫_ℝ := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ => by
        rw [RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hnx, hny, hin]; dsimp [refQ]; ring
  simp only [lap, hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, hsum_sq]
  ring

private lemma lap_refHEps_bound {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} {x y : Point d}
    (hx : x ∈ innerBall d) (hy : y ∈ unitBall d) :
    |lap (fun z : Point d => refHEps d ε x z) y| ≤
      (if d = 2 then 16 * cConst 2
       else (d : ℝ) * ((d : ℝ) - 2) * cConst d * (4 : ℝ) ^ (((d : ℝ) + 2) / 2)) * ε ^ 2 := by
  have hy32 : y ∈ ball (0 : Point d) (3 / 2) := ball_subset_ball (by norm_num) hy
  have hQ_ge : 1 / 4 ≤ refQ x y := (refQ_bounds hx (ball_subset_closedBall hy |> fun h => by simpa [mem_closedBall] using h)).1
  have hs_ge : 1 / 4 ≤ refQ x y + ε ^ 2 := by linarith [sq_nonneg ε]
  have hs_pos : 0 < refQ x y + ε ^ 2 := by linarith
  have hx_le : ‖x‖ ^ 2 ≤ 1 / 4 := by
    have : ‖x‖ < 1 / 2 := by simpa [innerBall, mem_ball] using hx
    nlinarith [norm_nonneg x]
  by_cases h2 : d = 2
  · subst h2
    have hfun : (fun z : Point 2 => refHEps 2 ε x z) =
        fun z => -(cConst 2) * Real.log (refQ x z + ε ^ 2) := by ext z; simp [refHEps]
    rw [hfun, if_pos rfl]
    have hlap := lap_refQ_comp (ε := ε) hx hy32
      (h := fun t => -(cConst 2) * Real.log t)
      (h' := fun t => -(cConst 2) * t⁻¹)
      (h'' := fun t => cConst 2 * (t ^ 2)⁻¹)
      (fun t ht => (Real.hasDerivAt_log ht.ne').const_mul _)
      (fun t ht => by
        have h1 := (hasDerivAt_inv ht.ne').const_mul (-(cConst 2))
        have hval : -(cConst 2) * (-(t ^ 2)⁻¹) = cConst 2 * (t ^ 2)⁻¹ := by ring
        exact hval ▸ h1)
    rw [hlap]
    have halg : 2 * (2 : ℕ) * ‖x‖ ^ 2 * (-(cConst 2) * (refQ x y + ε ^ 2)⁻¹) +
        4 * ‖x‖ ^ 2 * refQ x y * (cConst 2 * ((refQ x y + ε ^ 2) ^ 2)⁻¹) =
        -(4 * cConst 2 * ‖x‖ ^ 2 * ((refQ x y + ε ^ 2) ^ 2)⁻¹ * ε ^ 2) := by
      have hne : refQ x y + ε ^ 2 ≠ 0 := hs_pos.ne'
      push_cast; field_simp; ring
    rw [halg, abs_neg]
    have hc2 := cConst_pos (show 2 ≤ 2 by norm_num)
    have hnn : 0 ≤ 4 * cConst 2 * ‖x‖ ^ 2 * ((refQ x y + ε ^ 2) ^ 2)⁻¹ * ε ^ 2 := by positivity
    rw [abs_of_nonneg hnn]
    have hinv : ((refQ x y + ε ^ 2) ^ 2)⁻¹ ≤ 16 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      nlinarith
    have h1 : 4 * cConst 2 * ‖x‖ ^ 2 * ((refQ x y + ε ^ 2) ^ 2)⁻¹ ≤ 16 * cConst 2 := by
      calc 4 * cConst 2 * ‖x‖ ^ 2 * ((refQ x y + ε ^ 2) ^ 2)⁻¹
          ≤ 4 * cConst 2 * (1 / 4) * 16 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hx_le (by positivity)) hinv
              (by positivity) (by positivity)
        _ = 16 * cConst 2 := by ring
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)
  · have hfun : (fun z : Point d => refHEps d ε x z) =
        fun z => cConst d * (refQ x z + ε ^ 2) ^ ((2 - (d : ℝ)) / 2) := by
      ext z; simp [refHEps, h2]
    rw [hfun, if_neg h2]
    have hlap := lap_refQ_comp (ε := ε) hx hy32
      (h := fun t => cConst d * t ^ ((2 - (d : ℝ)) / 2))
      (h' := fun t => cConst d * ((2 - (d : ℝ)) / 2) * t ^ (-(d : ℝ) / 2))
      (h'' := fun t => cConst d * ((d : ℝ) * ((d : ℝ) - 2) / 4) * t ^ (-((d : ℝ) + 2) / 2))
      (fun t ht => by
        have h1 := (Real.hasDerivAt_rpow_const (p := (2 - (d : ℝ)) / 2) (Or.inl ht.ne')).const_mul (cConst d)
        have hval : cConst d * ((2 - (d : ℝ)) / 2 * t ^ ((2 - (d : ℝ)) / 2 - 1)) =
            cConst d * ((2 - (d : ℝ)) / 2) * t ^ (-(d : ℝ) / 2) := by
          have hexp : (2 - (d : ℝ)) / 2 - 1 = -(d : ℝ) / 2 := by ring
          rw [hexp]; ring
        exact hval ▸ h1)
      (fun t ht => by
        have h1 := (Real.hasDerivAt_rpow_const (p := -(d : ℝ) / 2) (Or.inl ht.ne')).const_mul
          (cConst d * ((2 - (d : ℝ)) / 2))
        have hval : cConst d * ((2 - (d : ℝ)) / 2) * (-(d : ℝ) / 2 * t ^ (-(d : ℝ) / 2 - 1)) =
            cConst d * ((d : ℝ) * ((d : ℝ) - 2) / 4) * t ^ (-((d : ℝ) + 2) / 2) := by
          have hexp : -(d : ℝ) / 2 - 1 = -((d : ℝ) + 2) / 2 := by ring
          rw [hexp]; ring
        exact hval ▸ h1)
    rw [hlap]
    have hpow_s : (refQ x y + ε ^ 2) ^ (-(d : ℝ) / 2) =
        (refQ x y + ε ^ 2) ^ (-((d : ℝ) + 2) / 2) * (refQ x y + ε ^ 2) := by
      rw [← Real.rpow_add_one hs_pos.ne']; congr 1; ring
    have halg : 2 * (d : ℝ) * ‖x‖ ^ 2 * (cConst d * ((2 - (d : ℝ)) / 2) * (refQ x y + ε ^ 2) ^ (-(d : ℝ) / 2)) +
        4 * ‖x‖ ^ 2 * refQ x y * (cConst d * ((d : ℝ) * ((d : ℝ) - 2) / 4) * (refQ x y + ε ^ 2) ^ (-((d : ℝ) + 2) / 2)) =
        -((d : ℝ) * ((d : ℝ) - 2) * cConst d * ‖x‖ ^ 2 * (refQ x y + ε ^ 2) ^ (-((d : ℝ) + 2) / 2) * ε ^ 2) := by
      rw [hpow_s]; ring
    rw [halg, abs_neg]
    have hc := cConst_pos hd
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
    have hcoeff_pos : 0 < (d : ℝ) * ((d : ℝ) - 2) * cConst d :=
      mul_pos (mul_pos (by linarith) (by linarith)) hc
    have hnn : 0 ≤ (d : ℝ) * ((d : ℝ) - 2) * cConst d * ‖x‖ ^ 2 *
        (refQ x y + ε ^ 2) ^ (-((d : ℝ) + 2) / 2) * ε ^ 2 :=
      mul_nonneg (mul_nonneg (mul_nonneg hcoeff_pos.le (sq_nonneg _)) (by positivity)) (sq_nonneg _)
    rw [abs_of_nonneg hnn]
    have hpow_le : (refQ x y + ε ^ 2) ^ (-((d : ℝ) + 2) / 2) ≤ (4 : ℝ) ^ (((d : ℝ) + 2) / 2) := by
      calc (refQ x y + ε ^ 2) ^ (-((d : ℝ) + 2) / 2)
          ≤ (1 / 4 : ℝ) ^ (-((d : ℝ) + 2) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) hs_ge (by linarith)
        _ = (4 : ℝ) ^ (((d : ℝ) + 2) / 2) := by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf
    have h1 : (d : ℝ) * ((d : ℝ) - 2) * cConst d * ‖x‖ ^ 2 *
        (refQ x y + ε ^ 2) ^ (-((d : ℝ) + 2) / 2) ≤
        (d : ℝ) * ((d : ℝ) - 2) * cConst d * (4 : ℝ) ^ (((d : ℝ) + 2) / 2) := by
      have hnx1 : ‖x‖ ^ 2 ≤ 1 := by linarith
      calc (d : ℝ) * ((d : ℝ) - 2) * cConst d * ‖x‖ ^ 2 * (refQ x y + ε ^ 2) ^ (-((d : ℝ) + 2) / 2)
          ≤ (d : ℝ) * ((d : ℝ) - 2) * cConst d * 1 * (4 : ℝ) ^ (((d : ℝ) + 2) / 2) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hnx1 hcoeff_pos.le) hpow_le
              (by positivity) (by linarith)
        _ = (d : ℝ) * ((d : ℝ) - 2) * cConst d * (4 : ℝ) ^ (((d : ℝ) + 2) / 2) := by ring
    exact mul_le_mul_of_nonneg_right h1 (sq_nonneg ε)

/-- Boundary vanishing bound: `|greenEps d ε x y| ≤ L_d * (1 - ‖y‖)` when `x ∈ innerBall d` and `3/4 ≤ ‖y‖ ≤ 1`. -/
private lemma abs_greenEps_boundary_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} {x y : Point d}
    (hx : x ∈ innerBall d) (hy_lo : 3 / 4 ≤ ‖y‖) (hy_hi : ‖y‖ ≤ 1) :
    |greenEps d ε x y| ≤
      (if d = 2 then 32 * cConst 2
       else ((d : ℝ) - 2) * cConst d * (16 : ℝ) ^ ((d : ℝ) / 2)) * (1 - ‖y‖) := by
  have hx_lt : ‖x‖ < 1 / 2 := by simpa [innerBall, mem_ball] using hx
  have hdiff_ge : 1 / 4 ≤ ‖x - y‖ := by
    have htri : ‖y‖ - ‖x‖ ≤ ‖x - y‖ := by
      have := norm_sub_norm_le y x; rw [norm_sub_rev] at this; exact this
    linarith
  have ha_ge : 1 / 16 ≤ ‖x - y‖ ^ 2 + ε ^ 2 := by nlinarith [sq_nonneg ε]
  have hQ_ge : ‖x - y‖ ^ 2 + ε ^ 2 ≤ refQ x y + ε ^ 2 := by
    linarith [(refQ_bounds hx hy_hi).2.2]
  have hdiff_Q : (refQ x y + ε ^ 2) - (‖x - y‖ ^ 2 + ε ^ 2) ≤ 2 * (1 - ‖y‖) := by
    rw [refQ_eq_norm_sub_sq_add]
    have h1x : 1 - ‖x‖ ^ 2 ≤ 1 := by linarith [sq_nonneg ‖x‖]
    have h1y : 1 - ‖y‖ ^ 2 = (1 + ‖y‖) * (1 - ‖y‖) := by ring
    have h1y_le : 1 - ‖y‖ ^ 2 ≤ 2 * (1 - ‖y‖) := by nlinarith
    have h1y_nn : 0 ≤ 1 - ‖y‖ ^ 2 := by nlinarith
    nlinarith
  set a : ℝ := ‖x - y‖ ^ 2 + ε ^ 2
  set b : ℝ := refQ x y + ε ^ 2
  have ha_pos : 0 < a := by linarith
  have hab : a ≤ b := hQ_ge
  by_cases h2 : d = 2
  · subst h2
    simp only [greenEps, phiEps, refHEps, ↓reduceIte]
    have hc2 := cConst_pos (show 2 ≤ 2 by norm_num)
    have hrew : -(cConst 2) * Real.log a - -(cConst 2) * Real.log b =
        cConst 2 * Real.log (b / a) := by
      rw [Real.log_div (by linarith) ha_pos.ne']; ring
    rw [hrew, abs_mul, abs_of_pos hc2, abs_of_nonneg (Real.log_nonneg ((one_le_div ha_pos).mpr hab))]
    have hlog_le : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) ha_pos)
    have hratio : b / a - 1 ≤ 32 * (1 - ‖y‖) := by
      rw [div_sub_one ha_pos.ne', div_le_iff₀ ha_pos]
      have : 0 ≤ 1 - ‖y‖ := by linarith
      nlinarith
    calc cConst 2 * Real.log (b / a) ≤ cConst 2 * (32 * (1 - ‖y‖)) :=
          mul_le_mul_of_nonneg_left (hlog_le.trans hratio) hc2.le
      _ = 32 * cConst 2 * (1 - ‖y‖) := by ring
  · simp only [greenEps, phiEps, refHEps, h2, ↓reduceIte]
    have hc := cConst_pos hd
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
    have hpow_le : b ^ ((2 - (d : ℝ)) / 2) ≤ a ^ ((2 - (d : ℝ)) / 2) :=
      Real.rpow_le_rpow_of_nonpos ha_pos hab (by linarith)
    have hsub_nn : 0 ≤ cConst d * a ^ ((2 - (d : ℝ)) / 2) - cConst d * b ^ ((2 - (d : ℝ)) / 2) := by
      nlinarith
    rw [abs_of_nonneg hsub_nn]
    -- MVT on `t ↦ t^((2-d)/2)` on `[a, b]`
    have hmvt : a ^ ((2 - (d : ℝ)) / 2) - b ^ ((2 - (d : ℝ)) / 2) ≤
        ((d : ℝ) - 2) / 2 * a ^ (-(d : ℝ) / 2) * (b - a) := by
      rcases eq_or_lt_of_le hab with heq | hlt
      · rw [heq]; simp
      · obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_deriv_eq_slope (fun t : ℝ => t ^ ((2 - (d : ℝ)) / 2)) hlt
          (continuousOn_id.rpow_const fun t ht => Or.inl (by show t ≠ 0; linarith [ht.1]))
          (fun t ht => (Real.hasDerivAt_rpow_const (p := (2 - (d : ℝ)) / 2)
            (Or.inl (by linarith [ht.1]))).differentiableAt.differentiableWithinAt)
        have hξ_pos : 0 < ξ := by linarith [hξ_mem.1]
        have hd_ξ : deriv (fun t : ℝ => t ^ ((2 - (d : ℝ)) / 2)) ξ =
            ((2 - (d : ℝ)) / 2) * ξ ^ (-(d : ℝ) / 2) := by
          have h1 := Real.hasDerivAt_rpow_const (x := ξ) (p := (2 - (d : ℝ)) / 2) (Or.inl hξ_pos.ne')
          rw [h1.deriv]
          congr 2; ring
        rw [hd_ξ] at hξ_eq
        have hba : 0 < b - a := sub_pos.mpr hlt
        have hdiff_eq : a ^ ((2 - (d : ℝ)) / 2) - b ^ ((2 - (d : ℝ)) / 2) =
            ((d : ℝ) - 2) / 2 * ξ ^ (-(d : ℝ) / 2) * (b - a) := by
          have := (eq_div_iff hba.ne').mp hξ_eq
          linarith
        rw [hdiff_eq]
        have hξ_pow : ξ ^ (-(d : ℝ) / 2) ≤ a ^ (-(d : ℝ) / 2) :=
          Real.rpow_le_rpow_of_nonpos ha_pos hξ_mem.1.le (by linarith)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hξ_pow (by linarith)) hba.le
    have ha_pow : a ^ (-(d : ℝ) / 2) ≤ (16 : ℝ) ^ ((d : ℝ) / 2) := by
      calc a ^ (-(d : ℝ) / 2) ≤ (1 / 16 : ℝ) ^ (-(d : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) ha_ge (by linarith)
        _ = (16 : ℝ) ^ ((d : ℝ) / 2) := by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf
    calc cConst d * a ^ ((2 - (d : ℝ)) / 2) - cConst d * b ^ ((2 - (d : ℝ)) / 2)
        = cConst d * (a ^ ((2 - (d : ℝ)) / 2) - b ^ ((2 - (d : ℝ)) / 2)) := by ring
      _ ≤ cConst d * (((d : ℝ) - 2) / 2 * a ^ (-(d : ℝ) / 2) * (b - a)) :=
          mul_le_mul_of_nonneg_left hmvt hc.le
      _ ≤ cConst d * (((d : ℝ) - 2) / 2 * (16 : ℝ) ^ ((d : ℝ) / 2) * (2 * (1 - ‖y‖))) := by
          refine mul_le_mul_of_nonneg_left ?_ hc.le
          refine mul_le_mul (mul_le_mul_of_nonneg_left ha_pow (by linarith))
            hdiff_Q (by linarith) (mul_nonneg (by linarith) (by positivity))
      _ = ((d : ℝ) - 2) * cConst d * (16 : ℝ) ^ ((d : ℝ) / 2) * (1 - ‖y‖) := by ring

/-! ### Module 4b: Approximate identity, exact regularized identity, dominance bounds, and Green representation -/

private lemma approx_identity_phiEps {d : ℕ} (hd : 2 ≤ d) {ψ : Point d → ℝ}
    (hψ_cont : Continuous ψ) (hψ_sub : tsupport ψ ⊆ innerBall d)
    (hψ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ x : Point d, |ψ x| ≤ M) :
    (∀ y : Point d, Tendsto (fun ε : ℝ =>
      ∫ x in innerBall d, (-(lap (phiEps d ε) (x - y))) * ψ x) (𝓝[>] 0) (𝓝 (ψ y))) ∧
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ε : ℝ, 0 < ε → ∀ y : Point d,
      |∫ x in innerBall d, (-(lap (phiEps d ε) (x - y))) * ψ x| ≤ M := by
  obtain ⟨M, hMnn, hM⟩ := hψ_bdd
  have hchange : ∀ ε : ℝ, 0 < ε → ∀ y : Point d,
      (∫ x in innerBall d, (-(lap (phiEps d ε) (x - y))) * ψ x) =
        ∫ z : Point d, (cConst d * rho d z) * ψ (y + ε • z) := fun ε hε y => by
    have hset : (∫ x in innerBall d, (-(lap (phiEps d ε) (x - y))) * ψ x) =
        ∫ x : Point d, (-(lap (phiEps d ε) (x - y))) * ψ x :=
      setIntegral_eq_integral_of_tsupport_subset
        (show tsupport ((fun x => -(lap (phiEps d ε) (x - y))) * ψ) ⊆ innerBall d from
          tsupport_mul_subset_right.trans hψ_sub)
    rw [hset]
    have hshift : (∫ x : Point d, (-(lap (phiEps d ε) (x - y))) * ψ x) =
        ∫ w : Point d, (-(lap (phiEps d ε) w)) * ψ (y + w) := by
      have := integral_add_left_eq_self (μ := volume)
        (fun w : Point d => (-(lap (phiEps d ε) (w - y))) * ψ w) y
      rw [← this]
      refine integral_congr_ae (ae_of_all _ fun w => ?_)
      simp [add_sub_cancel_left]
    rw [hshift]
    have huniv : ((ε • ·) '' (univ : Set (Point d))) = univ := by
      ext w; simp only [mem_image, mem_univ, true_and, iff_true]
      exact ⟨ε⁻¹ • w, by rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]⟩
    have hsc := integral_smul_set hε MeasurableSet.univ
      (fun w : Point d => (-(lap (phiEps d ε) w)) * ψ (y + w))
    rw [huniv, Measure.restrict_univ] at hsc
    rw [hsc, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    rw [lap_phiEps hd hε (ε • z), neg_neg, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
    have hcancel : ε ^ d * (cConst d * ε ^ (-(d : ℝ)) * rho d z) = cConst d * rho d z := by
      calc ε ^ d * (cConst d * ε ^ (-(d : ℝ)) * rho d z)
          = cConst d * (ε ^ (d : ℝ) * ε ^ (-(d : ℝ))) * rho d z := by
            rw [Real.rpow_natCast]; ring
        _ = cConst d * 1 * rho d z := by
            rw [← Real.rpow_add hε, add_neg_cancel, Real.rpow_zero]
        _ = cConst d * rho d z := by ring
    calc ε ^ d * (cConst d * ε ^ (-(d : ℝ)) * rho d z * ψ (y + ε • z))
        = (ε ^ d * (cConst d * ε ^ (-(d : ℝ)) * rho d z)) * ψ (y + ε • z) := by ring
      _ = cConst d * rho d z * ψ (y + ε • z) := by rw [hcancel]
  have hrho_int : Integrable (fun z : Point d => (cConst d * rho d z) * M) volume :=
    ((integrable_rho hd).const_mul (cConst d)).mul_const M
  have hc_rho_1 : (∫ z : Point d, cConst d * rho d z) = 1 := by
    rw [integral_const_mul, cConst, inv_mul_cancel₀ (integral_rho_pos hd).ne']
  constructor
  · intro y
    have hev : (fun ε : ℝ => ∫ x in innerBall d, (-(lap (phiEps d ε) (x - y))) * ψ x) =ᶠ[𝓝[>] 0]
        fun ε => ∫ z : Point d, (cConst d * rho d z) * ψ (y + ε • z) :=
      Filter.mem_of_superset self_mem_nhdsWithin fun ε hε => hchange ε hε y
    rw [tendsto_congr' hev]
    have hlim_eq : ψ y = ∫ z : Point d, (cConst d * rho d z) * ψ y := by
      rw [integral_mul_const, hc_rho_1, one_mul]
    rw [hlim_eq]
    refine tendsto_integral_filter_of_dominated_convergence (fun z => (cConst d * rho d z) * M)
      ?_ ?_ hrho_int ?_
    · exact Eventually.of_forall fun ε =>
        ((continuous_const.mul (continuous_rho d)).mul
          (hψ_cont.comp (continuous_const.add (continuous_const_smul ε)))).aestronglyMeasurable
    · exact Eventually.of_forall fun ε => ae_of_all _ fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (cConst_pos hd).le (rho_pos hd z).le)]
        exact mul_le_mul_of_nonneg_left (hM _) (mul_nonneg (cConst_pos hd).le (rho_pos hd z).le)
    · refine ae_of_all _ fun z => ?_
      have harg : Tendsto (fun ε : ℝ => y + ε • z) (𝓝[>] 0) (𝓝 (y + (0 : ℝ) • z)) :=
        tendsto_const_nhds.add ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).smul_const z)
      rw [zero_smul, add_zero] at harg
      exact tendsto_const_nhds.mul ((hψ_cont.tendsto y).comp harg)
  · refine ⟨M, hMnn, fun ε hε y => ?_⟩
    rw [hchange ε hε y]
    calc |∫ z : Point d, (cConst d * rho d z) * ψ (y + ε • z)|
        ≤ ∫ z : Point d, |(cConst d * rho d z) * ψ (y + ε • z)| := abs_integral_le_integral_abs
      _ ≤ ∫ z : Point d, (cConst d * rho d z) * M := by
          have hint_lhs : Integrable (fun z : Point d => |(cConst d * rho d z) * ψ (y + ε • z)|) volume := by
            refine hrho_int.mono'
              (((continuous_const.mul (continuous_rho d)).mul
                (hψ_cont.comp (continuous_const.add (continuous_const_smul ε)))).abs.aestronglyMeasurable)
              (ae_of_all _ fun z => ?_)
            rw [Real.norm_eq_abs, abs_abs, abs_mul,
              abs_of_nonneg (mul_nonneg (cConst_pos hd).le (rho_pos hd z).le)]
            exact mul_le_mul_of_nonneg_left (hM _) (mul_nonneg (cConst_pos hd).le (rho_pos hd z).le)
          refine integral_mono hint_lhs hrho_int fun z => ?_
          rw [abs_mul, abs_of_nonneg (mul_nonneg (cConst_pos hd).le (rho_pos hd z).le)]
          exact mul_le_mul_of_nonneg_left (hM _) (mul_nonneg (cConst_pos hd).le (rho_pos hd z).le)
      _ = M := by rw [integral_mul_const, hc_rho_1, one_mul]

/-- Exact regularized identity: for every `x ∈ innerBall d` and `ε > 0`,
    `∫_{B_1} (Δ_y greenEps d ε x y) u(y) dy = ∫_{B_1} f(y) greenEps d ε x y dy`. -/
private lemma dirichletSolution_greenEps_eq {d : ℕ} (hd : 2 ≤ d)
    {u f : Point d → ℝ} {g : Point d → Point d} (hsol : dirichletSolution u f g)
    {x : Point d} (hx : x ∈ innerBall d) {ε : ℝ} (hε : 0 < ε) :
    (∫ y in unitBall d, lap (greenEps d ε x) y * u y) =
      ∫ y in unitBall d, f y * greenEps d ε x y := by
  rcases hsol with ⟨⟨hu_int, hg_int, v, hv_test, hv_lim⟩, hf_int, hweak⟩
  have hG_cd : ContDiffOn ℝ ∞ (greenEps d ε x) (ball (0 : Point d) (3 / 2)) := by
    have hphi : ContDiff ℝ ∞ (fun y : Point d => phiEps d ε (x - y)) :=
      (contDiff_phiEps hε).comp (contDiff_const.sub contDiff_id)
    exact hphi.contDiffOn.sub (contDiffOn_refHEps_right hx)
  have hG_cd2 : ContDiffOn ℝ 2 (greenEps d ε x) (ball (0 : Point d) (3 / 2)) :=
    hG_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hG_cd1 : ContDiffOn ℝ 1 (greenEps d ε x) (ball (0 : Point d) (3 / 2)) :=
    hG_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hG_cont : ContinuousOn (greenEps d ε x) (closedBall (0 : Point d) 1) :=
    hG_cd.continuousOn.mono (closedBall_subset_ball (by norm_num))
  have hG_fd_cont : ContinuousOn (fun y => fderiv ℝ (greenEps d ε x) y) (closedBall (0 : Point d) 1) := by
    have h1 : ContinuousOn (fun y => fderivWithin ℝ (greenEps d ε x) (ball (0 : Point d) (3 / 2)) y)
        (ball (0 : Point d) (3 / 2)) :=
      (hG_cd1.fderivWithin (m := 0) isOpen_ball.uniqueDiffOn (by norm_num)).continuousOn
    refine (h1.mono (closedBall_subset_ball (by norm_num))).congr fun y hy => ?_
    exact (fderivWithin_of_isOpen isOpen_ball (closedBall_subset_ball (by norm_num : (1 : ℝ) < 3 / 2) hy)).symm
  have hG_grad_cont : ContinuousOn (gradient (greenEps d ε x)) (closedBall (0 : Point d) 1) :=
    ((InnerProductSpace.toDual ℝ (Point d)).symm.continuous.comp_continuousOn hG_fd_cont).congr fun y _ => by
      simp only [Function.comp_apply, ← toDual_gradient, LinearIsometryEquiv.symm_apply_apply]
  have hG_lap_cont : ContinuousOn (lap (greenEps d ε x)) (closedBall (0 : Point d) 1) := by
    have hlap_cd : ContinuousOn (lap (greenEps d ε x)) (ball (0 : Point d) (3 / 2)) := by
      refine continuousOn_finsetSum _ fun i _ => ?_
      exact (contDiffOn_partialDeriv (n := 0) i isOpen_ball
        (contDiffOn_partialDeriv (n := 1) i isOpen_ball hG_cd2)).continuousOn
    exact hlap_cd.mono (closedBall_subset_ball (by norm_num))
  obtain ⟨MG, hMG⟩ := (isCompact_closedBall (0 : Point d) 1).exists_bound_of_continuousOn hG_cont
  obtain ⟨MD, hMD⟩ := (isCompact_closedBall (0 : Point d) 1).exists_bound_of_continuousOn hG_fd_cont
  obtain ⟨ML, hML⟩ := (isCompact_closedBall (0 : Point d) 1).exists_bound_of_continuousOn hG_lap_cont
  -- Step 1: Test `hweak` against `y ↦ greenEps d ε x y * radialCutoff d k y` and let `k → ∞`
  have hstep1 : (∫ y in unitBall d, f y * greenEps d ε x y) =
      -(∫ y in unitBall d, fderiv ℝ (greenEps d ε x) y (g y)) := by
    let Φ : ℕ → Point d → ℝ := fun k y => greenEps d ε x y * radialCutoff d k y
    have hΦ_test : ∀ k : ℕ, 2 ≤ k → testFunction (Φ k) := fun k hk => by
      have hχ := testFunction_radialCutoff (d := d) hk
      have hsub32 : tsupport (radialCutoff d k) ⊆ ball (0 : Point d) (3 / 2) :=
        hχ.2.2.trans (ball_subset_ball (by norm_num))
      have hcd : ContDiff ℝ ∞ (Φ k) :=
        contDiff_mul_of_tsupport_subset isOpen_ball hG_cd hχ.1 hsub32
      have hts : tsupport (Φ k) ⊆ tsupport (radialCutoff d k) :=
        show tsupport (greenEps d ε x * radialCutoff d k) ⊆ tsupport (radialCutoff d k) from
          tsupport_mul_subset_right
      exact ⟨hcd, hχ.2.1.of_isClosed_subset isClosed_closure hts, hts.trans hχ.2.2⟩
    have hweak_k : ∀ k : ℕ, 8 ≤ k →
        (∫ y in unitBall d, f y * (greenEps d ε x y * radialCutoff d k y)) =
          -(∫ y in unitBall d, fderiv ℝ (Φ k) y (g y)) := fun k hk =>
      hweak (Φ k) (hΦ_test k (by omega))
    -- Left-hand side limit as `k → ∞`
    have hLHS_lim : Tendsto (fun k : ℕ => ∫ y in unitBall d, f y * (greenEps d ε x y * radialCutoff d k y))
        atTop (𝓝 (∫ y in unitBall d, f y * greenEps d ε x y)) := by
      refine tendsto_integral_of_dominated_convergence (fun y => max MG 0 * ‖f y‖) ?_ ?_ ?_ ?_
      · intro k
        have hcont_k : ContinuousOn (fun y => greenEps d ε x y * radialCutoff d k y) (unitBall d) :=
          (hG_cont.mono ball_subset_closedBall).mul
            (contDiff_smoothStep.continuous.comp
              (continuous_const.mul (continuous_const.sub (continuous_norm.pow 2)))).continuousOn
        exact hf_int.aestronglyMeasurable.mul (hcont_k.aestronglyMeasurable (measurableSet_unitBall d))
      · exact hf_int.norm.const_mul (max MG 0)
      · intro k
        refine (ae_restrict_iff' (measurableSet_unitBall d)).mpr (ae_of_all _ fun y hy => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
        have hcut_nn : 0 ≤ radialCutoff d k y := smoothStep_nonneg _
        rw [abs_of_nonneg hcut_nn]
        have h1 : |greenEps d ε x y| * radialCutoff d k y ≤ max MG 0 := by
          calc |greenEps d ε x y| * radialCutoff d k y
              ≤ max MG 0 * 1 := mul_le_mul ((hMG y (ball_subset_closedBall hy)).trans (le_max_left _ _))
                (smoothStep_le_one _) (smoothStep_nonneg _) (le_max_right _ _)
            _ = max MG 0 := mul_one _
        calc |f y| * (|greenEps d ε x y| * radialCutoff d k y)
            ≤ |f y| * max MG 0 := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
          _ = max MG 0 * |f y| := mul_comm _ _
      · refine (ae_restrict_iff' (measurableSet_unitBall d)).mpr (ae_of_all _ fun y hy => ?_)
        have hy_lt : ‖y‖ < 1 := by simpa [unitBall, mem_ball] using hy
        have h1y : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
        obtain ⟨K, hK⟩ := exists_nat_gt (2 / (1 - ‖y‖ ^ 2))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop K] with k hk
        have harg : 2 ≤ (k : ℝ) * (1 - ‖y‖ ^ 2) := by
          have hk' : 2 / (1 - ‖y‖ ^ 2) < (k : ℝ) := lt_of_lt_of_le hK (Nat.cast_le.mpr hk)
          exact ((div_lt_iff₀ h1y).mp hk').le
        simp [radialCutoff, smoothStep_eq_one harg]
    -- Right-hand side limit as `k → ∞`
    obtain ⟨Mb, hMb⟩ := (isCompact_Icc (a := (1 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      (stepBump.contDiff_normed (n := 0)).continuous.continuousOn
    set Bb : ℝ := max Mb 0
    have hstep_le : ∀ s : ℝ, stepBump.normed volume s ≤ Bb := fun s => by
      by_cases hs : s ∈ Ioo (1 : ℝ) 2
      · have h1 := hMb s (Ioo_subset_Icc_self hs)
        rw [Real.norm_eq_abs, abs_of_nonneg (stepBump.nonneg_normed s)] at h1
        exact h1.trans (le_max_left _ _)
      · rw [stepBump_zero_of_notMem hs]; exact le_max_right _ _
    set Lb : ℝ := if d = 2 then 32 * cConst 2
      else ((d : ℝ) - 2) * cConst d * (16 : ℝ) ^ ((d : ℝ) / 2)
    have hLb_nn : 0 ≤ Lb := by
      dsimp [Lb]; split_ifs
      · have := cConst_pos (show 2 ≤ 2 by norm_num); positivity
      · have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
        exact mul_nonneg (mul_nonneg (by linarith) (cConst_pos hd).le) (by positivity)
    have hRHS_lim : Tendsto (fun k : ℕ => -(∫ y in unitBall d, fderiv ℝ (Φ k) y (g y)))
        atTop (𝓝 (-(∫ y in unitBall d, fderiv ℝ (greenEps d ε x) y (g y)))) := by
      apply Tendsto.neg
      have hfd_Φ : ∀ k : ℕ, ∀ y ∈ unitBall d,
          fderiv ℝ (Φ k) y (g y) =
            radialCutoff d k y * fderiv ℝ (greenEps d ε x) y (g y) +
              greenEps d ε x y * fderiv ℝ (radialCutoff d k) y (g y) := fun k y hy => by
        have h1 : DifferentiableAt ℝ (greenEps d ε x) y :=
          (hG_cd1.contDiffAt (isOpen_ball.mem_nhds (ball_subset_ball (by norm_num) hy))).differentiableAt (by simp)
        have h2 : DifferentiableAt ℝ (radialCutoff d k) y := by
          have hsq : ContDiff ℝ 1 (fun z : Point d => (k : ℝ) * (1 - ‖z‖ ^ 2)) := by
            have heq : (fun z : Point d => ‖z‖ ^ 2) = fun z => ⟪z, z⟫_ℝ :=
              funext fun z => (real_inner_self_eq_norm_sq z).symm
            have h' : ContDiff ℝ 1 (fun z : Point d => ‖z‖ ^ 2) := by
              rw [heq]; exact contDiff_id.inner ℝ contDiff_id
            exact contDiff_const.mul (contDiff_const.sub h')
          exact ((contDiff_smoothStep.of_le (WithTop.coe_le_coe.mpr le_top)).comp hsq).differentiable (by simp) y
        have hmul := (h1.hasFDerivAt.mul h2.hasFDerivAt).fderiv
        change (fderiv ℝ (greenEps d ε x * radialCutoff d k) y) (g y) = _
        rw [hmul]
        simp only [add_apply, smul_apply, smul_eq_mul]
        ring
      refine tendsto_integral_filter_of_dominated_convergence
        (fun y => (max MD 0 + 4 * Lb * Bb) * ‖g y‖) ?_ ?_ (hg_int.norm.const_mul _) ?_
      · refine Eventually.of_forall fun k => ?_
        have hmeas1 : AEStronglyMeasurable (fun y => radialCutoff d k y * fderiv ℝ (greenEps d ε x) y (g y))
            (volume.restrict (unitBall d)) := by
          have hc1 : ContinuousOn (fun y => radialCutoff d k y) (unitBall d) :=
            (contDiff_smoothStep.continuous.comp
              (continuous_const.mul (continuous_const.sub (continuous_norm.pow 2)))).continuousOn
          have hm_fd : AEStronglyMeasurable (fun y => fderiv ℝ (greenEps d ε x) y (g y))
              (volume.restrict (unitBall d)) := by
            have heq : (fun y => fderiv ℝ (greenEps d ε x) y (g y)) =
                fun y => ⟪gradient (greenEps d ε x) y, g y⟫_ℝ :=
              funext fun y => (inner_gradient_left (f := greenEps d ε x) (x := y) (y := g y)).symm
            rw [heq]
            exact continuous_inner.comp_aestronglyMeasurable
              ((hG_grad_cont.mono ball_subset_closedBall |>.aestronglyMeasurable (measurableSet_unitBall d)).prodMk
                hg_int.aestronglyMeasurable)
          exact (hc1.aestronglyMeasurable (measurableSet_unitBall d)).mul hm_fd
        have hmeas2 : AEStronglyMeasurable (fun y => greenEps d ε x y * fderiv ℝ (radialCutoff d k) y (g y))
            (volume.restrict (unitBall d)) := by
          have hm_cut : AEStronglyMeasurable (fun y => fderiv ℝ (radialCutoff d k) y (g y))
              (volume.restrict (unitBall d)) := by
            have heq : (fun y => fderiv ℝ (radialCutoff d k) y (g y)) =
                fun y => -(2 * (k : ℝ)) * stepBump.normed volume ((k : ℝ) * (1 - ‖y‖ ^ 2)) * ⟪y, g y⟫_ℝ :=
              funext fun y => fderiv_radialCutoff k y (g y)
            rw [heq]
            have hc : Continuous (fun y : Point d => -(2 * (k : ℝ)) *
                stepBump.normed volume ((k : ℝ) * (1 - ‖y‖ ^ 2))) :=
              continuous_const.mul ((stepBump.contDiff_normed (n := 0)).continuous.comp
                (continuous_const.mul (continuous_const.sub (continuous_norm.pow 2))))
            exact hc.aestronglyMeasurable.mul
              (continuous_inner.comp_aestronglyMeasurable
                (continuous_id.aestronglyMeasurable.prodMk hg_int.aestronglyMeasurable))
          exact (hG_cont.mono ball_subset_closedBall |>.aestronglyMeasurable (measurableSet_unitBall d)).mul hm_cut
        exact (hmeas1.add hmeas2).congr ((ae_restrict_iff' (measurableSet_unitBall d)).mpr
          (ae_of_all _ fun y hy => (hfd_Φ k y hy).symm))
      · filter_upwards [eventually_ge_atTop 8] with k hk
        refine (ae_restrict_iff' (measurableSet_unitBall d)).mpr (ae_of_all _ fun y hy => ?_)
        rw [hfd_Φ k y hy, Real.norm_eq_abs]
        have hy_norm : ‖y‖ < 1 := by simpa [unitBall, mem_ball] using hy
        have hterm1 : |radialCutoff d k y * fderiv ℝ (greenEps d ε x) y (g y)| ≤ max MD 0 * ‖g y‖ := by
          have hcut_nn : 0 ≤ radialCutoff d k y := smoothStep_nonneg _
          rw [abs_mul, abs_of_nonneg hcut_nn]
          calc radialCutoff d k y * |fderiv ℝ (greenEps d ε x) y (g y)|
              ≤ 1 * (‖fderiv ℝ (greenEps d ε x) y‖ * ‖g y‖) :=
                mul_le_mul (smoothStep_le_one _)
                  (by rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _)
                  (abs_nonneg _) zero_le_one
            _ ≤ max MD 0 * ‖g y‖ := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_right ((hMD y (ball_subset_closedBall hy)).trans (le_max_left _ _))
                  (norm_nonneg _)
        have hterm2 : |greenEps d ε x y * fderiv ℝ (radialCutoff d k) y (g y)| ≤ 4 * Lb * Bb * ‖g y‖ := by
          rw [fderiv_radialCutoff k y (g y)]
          by_cases harg : (k : ℝ) * (1 - ‖y‖ ^ 2) ∈ Ioo (1 : ℝ) 2
          · have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
            have hk8 : (8 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
            have h1y_le : 1 - ‖y‖ ^ 2 ≤ 2 / (k : ℝ) := by
              rw [le_div_iff₀ hk_pos]; linarith [harg.2]
            have hny_ge : 3 / 4 ≤ ‖y‖ := by
              have hsq : 3 / 4 ≤ ‖y‖ ^ 2 := by
                have h2k : 2 / (k : ℝ) ≤ 1 / 4 := by
                  rw [div_le_div_iff₀ hk_pos (by norm_num)]; linarith
                linarith
              nlinarith [norm_nonneg y]
            have hG_bd : |greenEps d ε x y| ≤ Lb * (1 - ‖y‖) :=
              abs_greenEps_boundary_le hd hx hny_ge hy_norm.le
            have h1y_lin : 1 - ‖y‖ ≤ 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
            have hG_k : |greenEps d ε x y| * (k : ℝ) ≤ 2 * Lb := by
              calc |greenEps d ε x y| * (k : ℝ)
                  ≤ Lb * (1 - ‖y‖) * (k : ℝ) := mul_le_mul_of_nonneg_right hG_bd hk_pos.le
                _ ≤ Lb * (1 - ‖y‖ ^ 2) * (k : ℝ) := by
                    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1y_lin hLb_nn) hk_pos.le
                _ = Lb * ((k : ℝ) * (1 - ‖y‖ ^ 2)) := by ring
                _ ≤ Lb * 2 := mul_le_mul_of_nonneg_left harg.2.le hLb_nn
                _ = 2 * Lb := by ring
            have hin : |⟪y, g y⟫_ℝ| ≤ ‖g y‖ := by
              calc |⟪y, g y⟫_ℝ| ≤ ‖y‖ * ‖g y‖ := abs_real_inner_le_norm _ _
                _ ≤ 1 * ‖g y‖ := mul_le_mul_of_nonneg_right hy_norm.le (norm_nonneg _)
                _ = ‖g y‖ := one_mul _
            calc |greenEps d ε x y * (-(2 * (k : ℝ)) * stepBump.normed volume ((k : ℝ) * (1 - ‖y‖ ^ 2)) * ⟪y, g y⟫_ℝ)|
                = |greenEps d ε x y| * (2 * (k : ℝ) * stepBump.normed volume ((k : ℝ) * (1 - ‖y‖ ^ 2)) * |⟪y, g y⟫_ℝ|) := by
                  rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (show 0 < 2 * (k : ℝ) by positivity),
                    abs_of_nonneg (stepBump.nonneg_normed _)]
              _ = 2 * (|greenEps d ε x y| * (k : ℝ)) * stepBump.normed volume ((k : ℝ) * (1 - ‖y‖ ^ 2)) * |⟪y, g y⟫_ℝ| := by ring
              _ ≤ 2 * (2 * Lb) * Bb * ‖g y‖ := by
                  refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hG_k (by norm_num))
                    (hstep_le _) (stepBump.nonneg_normed _) (by positivity))
                    hin (abs_nonneg _) (by positivity)
              _ = 4 * Lb * Bb * ‖g y‖ := by ring
          · rw [stepBump_zero_of_notMem harg]; simp only [mul_zero, zero_mul, abs_zero]
            have : 0 ≤ Bb := le_max_right _ _
            positivity
        calc |radialCutoff d k y * fderiv ℝ (greenEps d ε x) y (g y) +
                greenEps d ε x y * fderiv ℝ (radialCutoff d k) y (g y)|
            ≤ |radialCutoff d k y * fderiv ℝ (greenEps d ε x) y (g y)| +
                |greenEps d ε x y * fderiv ℝ (radialCutoff d k) y (g y)| := abs_add_le _ _
          _ ≤ max MD 0 * ‖g y‖ + 4 * Lb * Bb * ‖g y‖ := add_le_add hterm1 hterm2
          _ = (max MD 0 + 4 * Lb * Bb) * ‖g y‖ := by ring
      · refine (ae_restrict_iff' (measurableSet_unitBall d)).mpr (ae_of_all _ fun y hy => ?_)
        have hy_lt : ‖y‖ < 1 := by simpa [unitBall, mem_ball] using hy
        have h1y : 0 < 1 - ‖y‖ ^ 2 := by nlinarith [norm_nonneg y]
        obtain ⟨K, hK⟩ := exists_nat_gt (2 / (1 - ‖y‖ ^ 2))
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop (max K 1)] with k hk
        have hkK : K ≤ k := (le_max_left K 1).trans hk
        have harg : 2 < (k : ℝ) * (1 - ‖y‖ ^ 2) :=
          (div_lt_iff₀ h1y).mp (lt_of_lt_of_le hK (Nat.cast_le.mpr hkK))
        rw [hfd_Φ k y hy, fderiv_radialCutoff k y (g y), radialCutoff, smoothStep_eq_one harg.le,
          stepBump_zero_of_notMem (fun h => not_lt.mpr harg.le h.2)]
        ring
    exact tendsto_nhds_unique hLHS_lim (hRHS_lim.congr' (by
      filter_upwards [eventually_ge_atTop 8] with k hk using (hweak_k k hk).symm))
  -- Step 2: Use `v n → (u, g)` in `W^{1,1}` and `ibp_grad_lap_unitBall`
  have hstep2 : (∫ y in unitBall d, lap (greenEps d ε x) y * u y) =
      -(∫ y in unitBall d, fderiv ℝ (greenEps d ε x) y (g y)) := by
    have hvn_eq : ∀ n : ℕ, (∫ y in unitBall d, lap (greenEps d ε x) y * v n y) =
        -(∫ y in unitBall d, fderiv ℝ (greenEps d ε x) y (gradient (v n) y)) := fun n => by
      have h1 := ibp_grad_lap_unitBall (hG_cd2.mono (ball_subset_ball (by norm_num))) (hv_test n)
      rw [h1]
      congr 1
      refine setIntegral_congr_fun (measurableSet_unitBall d) fun y _ => ?_
      rw [← inner_gradient_left, real_inner_comm, inner_gradient_left]
    have hdiff_le : ∀ n : ℕ,
        |(∫ y in unitBall d, lap (greenEps d ε x) y * u y) +
          ∫ y in unitBall d, fderiv ℝ (greenEps d ε x) y (g y)| ≤
          (max ML 0 + max MD 0) *
            ∫ y in unitBall d, |v n y - u y| + ‖gradient (v n) y - g y‖ := fun n => by
      have hvn_u : IntegrableOn (v n) (unitBall d) volume :=
        ((hv_test n).1.continuous.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Point d) 1)).mono_set
          ball_subset_closedBall
      have hvn_grad : IntegrableOn (gradient (v n)) (unitBall d) volume := by
        have hv1 : ContDiff ℝ 1 (v n) := (hv_test n).1.of_le (WithTop.coe_le_coe.mpr le_top)
        have hfd : Continuous (fun y => fderiv ℝ (v n) y) := (hv1.fderiv_right (m := 0) (by norm_num)).continuous
        have hcg : Continuous (gradient (v n)) :=
          ((InnerProductSpace.toDual ℝ (Point d)).symm.continuous.comp hfd).congr fun y => by
            simp only [Function.comp_apply, ← toDual_gradient, LinearIsometryEquiv.symm_apply_apply]
        exact (hcg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Point d) 1)).mono_set
          ball_subset_closedBall
      have hint_lu : IntegrableOn (fun y => lap (greenEps d ε x) y * u y) (unitBall d) volume := by
        refine (hu_int.norm.const_mul (max ML 0)).mono'
          ((hG_lap_cont.mono ball_subset_closedBall |>.aestronglyMeasurable (measurableSet_unitBall d)).mul
            hu_int.aestronglyMeasurable)
          ((ae_restrict_iff' (measurableSet_unitBall d)).mpr (ae_of_all _ fun y hy => ?_))
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hML y (ball_subset_closedBall hy)).trans (le_max_left _ _))
          (abs_nonneg _)
      have hint_lv : IntegrableOn (fun y => lap (greenEps d ε x) y * v n y) (unitBall d) volume := by
        refine (hvn_u.norm.const_mul (max ML 0)).mono'
          ((hG_lap_cont.mono ball_subset_closedBall |>.aestronglyMeasurable (measurableSet_unitBall d)).mul
            hvn_u.aestronglyMeasurable)
          ((ae_restrict_iff' (measurableSet_unitBall d)).mpr (ae_of_all _ fun y hy => ?_))
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((hML y (ball_subset_closedBall hy)).trans (le_max_left _ _))
          (abs_nonneg _)
      have hint_fg : IntegrableOn (fun y => fderiv ℝ (greenEps d ε x) y (g y)) (unitBall d) volume := by
        have hm_fg : AEStronglyMeasurable (fun y => fderiv ℝ (greenEps d ε x) y (g y))
            (volume.restrict (unitBall d)) := by
          have heq : (fun y => fderiv ℝ (greenEps d ε x) y (g y)) =
              fun y => ⟪gradient (greenEps d ε x) y, g y⟫_ℝ :=
            funext fun y => (inner_gradient_left (f := greenEps d ε x) (x := y) (y := g y)).symm
          rw [heq]
          exact continuous_inner.comp_aestronglyMeasurable
            ((hG_grad_cont.mono ball_subset_closedBall |>.aestronglyMeasurable (measurableSet_unitBall d)).prodMk
              hg_int.aestronglyMeasurable)
        refine (hg_int.norm.const_mul (max MD 0)).mono' hm_fg
          ((ae_restrict_iff' (measurableSet_unitBall d)).mpr (ae_of_all _ fun y hy => ?_))
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((hMD y (ball_subset_closedBall hy)).trans (le_max_left _ _))
            (norm_nonneg _))
      have hint_fv : IntegrableOn (fun y => fderiv ℝ (greenEps d ε x) y (gradient (v n) y))
          (unitBall d) volume := by
        have hm_fv : AEStronglyMeasurable (fun y => fderiv ℝ (greenEps d ε x) y (gradient (v n) y))
            (volume.restrict (unitBall d)) := by
          have heq : (fun y => fderiv ℝ (greenEps d ε x) y (gradient (v n) y)) =
              fun y => ⟪gradient (greenEps d ε x) y, gradient (v n) y⟫_ℝ :=
            funext fun y => (inner_gradient_left (f := greenEps d ε x) (x := y) (y := gradient (v n) y)).symm
          rw [heq]
          exact continuous_inner.comp_aestronglyMeasurable
            ((hG_grad_cont.mono ball_subset_closedBall |>.aestronglyMeasurable (measurableSet_unitBall d)).prodMk
              hvn_grad.aestronglyMeasurable)
        refine (hvn_grad.norm.const_mul (max MD 0)).mono' hm_fv
          ((ae_restrict_iff' (measurableSet_unitBall d)).mpr (ae_of_all _ fun y hy => ?_))
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ((hMD y (ball_subset_closedBall hy)).trans (le_max_left _ _))
            (norm_nonneg _))
      have hrew : (∫ y in unitBall d, lap (greenEps d ε x) y * u y) +
            ∫ y in unitBall d, fderiv ℝ (greenEps d ε x) y (g y) =
          (∫ y in unitBall d, lap (greenEps d ε x) y * (u y - v n y)) +
            ∫ y in unitBall d, fderiv ℝ (greenEps d ε x) y (g y - gradient (v n) y) := by
        have h1 : (∫ y in unitBall d, lap (greenEps d ε x) y * (u y - v n y)) =
            (∫ y in unitBall d, lap (greenEps d ε x) y * u y) -
              ∫ y in unitBall d, lap (greenEps d ε x) y * v n y := by
          rw [← integral_sub hint_lu hint_lv]
          refine setIntegral_congr_fun (measurableSet_unitBall d) fun y _ => by ring
        have h2 : (∫ y in unitBall d, fderiv ℝ (greenEps d ε x) y (g y - gradient (v n) y)) =
            (∫ y in unitBall d, fderiv ℝ (greenEps d ε x) y (g y)) -
              ∫ y in unitBall d, fderiv ℝ (greenEps d ε x) y (gradient (v n) y) := by
          rw [← integral_sub hint_fg hint_fv]
          refine setIntegral_congr_fun (measurableSet_unitBall d) fun y _ => by rw [map_sub]
        linarith [hvn_eq n]
      rw [hrew]
      have hE_int : IntegrableOn (fun y => |v n y - u y| + ‖gradient (v n) y - g y‖) (unitBall d) volume :=
        (hvn_u.sub hu_int).abs.add (hvn_grad.sub hg_int).norm
      have hb1 : |∫ y in unitBall d, lap (greenEps d ε x) y * (u y - v n y)| ≤
          max ML 0 * ∫ y in unitBall d, |v n y - u y| + ‖gradient (v n) y - g y‖ := by
        calc |∫ y in unitBall d, lap (greenEps d ε x) y * (u y - v n y)|
            ≤ ∫ y in unitBall d, |lap (greenEps d ε x) y * (u y - v n y)| := abs_integral_le_integral_abs
          _ ≤ ∫ y in unitBall d, max ML 0 * (|v n y - u y| + ‖gradient (v n) y - g y‖) := by
              refine setIntegral_mono_on (by
                have heq : (fun y => |lap (greenEps d ε x) y * (u y - v n y)|) =
                    fun y => |lap (greenEps d ε x) y * u y - lap (greenEps d ε x) y * v n y| := by
                  ext y; ring_nf
                rw [heq]; exact (hint_lu.sub hint_lv).abs)
                (hE_int.const_mul _) (measurableSet_unitBall d) fun y hy => ?_
              rw [abs_mul, abs_sub_comm (u y) (v n y)]
              calc |lap (greenEps d ε x) y| * |v n y - u y|
                  ≤ max ML 0 * |v n y - u y| :=
                    mul_le_mul_of_nonneg_right ((hML y (ball_subset_closedBall hy)).trans (le_max_left _ _))
                      (abs_nonneg _)
                _ ≤ max ML 0 * (|v n y - u y| + ‖gradient (v n) y - g y‖) :=
                    mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (gradient (v n) y - g y)]) (le_max_right _ _)
          _ = max ML 0 * ∫ y in unitBall d, |v n y - u y| + ‖gradient (v n) y - g y‖ :=
              integral_const_mul _ _
      have hb2 : |∫ y in unitBall d, fderiv ℝ (greenEps d ε x) y (g y - gradient (v n) y)| ≤
          max MD 0 * ∫ y in unitBall d, |v n y - u y| + ‖gradient (v n) y - g y‖ := by
        calc |∫ y in unitBall d, fderiv ℝ (greenEps d ε x) y (g y - gradient (v n) y)|
            ≤ ∫ y in unitBall d, |fderiv ℝ (greenEps d ε x) y (g y - gradient (v n) y)| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ y in unitBall d, max MD 0 * (|v n y - u y| + ‖gradient (v n) y - g y‖) := by
              refine setIntegral_mono_on (by
                have heq : (fun y => |fderiv ℝ (greenEps d ε x) y (g y - gradient (v n) y)|) =
                    fun y => |fderiv ℝ (greenEps d ε x) y (g y) - fderiv ℝ (greenEps d ε x) y (gradient (v n) y)| := by
                  ext y; rw [map_sub]
                rw [heq]; exact (hint_fg.sub hint_fv).abs)
                (hE_int.const_mul _) (measurableSet_unitBall d) fun y hy => ?_
              calc |fderiv ℝ (greenEps d ε x) y (g y - gradient (v n) y)|
                  ≤ ‖fderiv ℝ (greenEps d ε x) y‖ * ‖g y - gradient (v n) y‖ := by
                    rw [← Real.norm_eq_abs]; exact ContinuousLinearMap.le_opNorm _ _
                _ = ‖fderiv ℝ (greenEps d ε x) y‖ * ‖gradient (v n) y - g y‖ := by rw [norm_sub_rev]
                _ ≤ max MD 0 * ‖gradient (v n) y - g y‖ :=
                    mul_le_mul_of_nonneg_right ((hMD y (ball_subset_closedBall hy)).trans (le_max_left _ _))
                      (norm_nonneg _)
                _ ≤ max MD 0 * (|v n y - u y| + ‖gradient (v n) y - g y‖) :=
                    mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (v n y - u y)]) (le_max_right _ _)
          _ = max MD 0 * ∫ y in unitBall d, |v n y - u y| + ‖gradient (v n) y - g y‖ :=
              integral_const_mul _ _
      calc |(∫ y in unitBall d, lap (greenEps d ε x) y * (u y - v n y)) +
              ∫ y in unitBall d, fderiv ℝ (greenEps d ε x) y (g y - gradient (v n) y)|
          ≤ |∫ y in unitBall d, lap (greenEps d ε x) y * (u y - v n y)| +
              |∫ y in unitBall d, fderiv ℝ (greenEps d ε x) y (g y - gradient (v n) y)| := abs_add_le _ _
        _ ≤ (max ML 0 + max MD 0) * ∫ y in unitBall d, |v n y - u y| + ‖gradient (v n) y - g y‖ := by
            linarith
    have hle0 : |(∫ y in unitBall d, lap (greenEps d ε x) y * u y) +
          ∫ y in unitBall d, fderiv ℝ (greenEps d ε x) y (g y)| ≤ 0 :=
      le_of_tendsto_of_tendsto' tendsto_const_nhds
        (by simpa using hv_lim.const_mul (max ML 0 + max MD 0)) hdiff_le
    linarith [abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))]
  linarith

/-! ### Module 4c: Dominance bounds, pointwise limits, and product integrability for `greenEps` and `gradX` -/

private lemma lap_sub_left_eq {d : ℕ} {φ : Point d → ℝ} (hφ : ContDiff ℝ 2 φ) (x y : Point d) :
    lap (fun z : Point d => φ (x - z)) y = lap φ (x - y) := by
  have hpd1 : ∀ i : Fin d, partialDeriv i (fun z : Point d => φ (x - z)) =
      fun z => -(partialDeriv i φ (x - z)) := fun i => funext fun z => by
    have hsub : HasFDerivAt (fun w : Point d => x - w) (-ContinuousLinearMap.id ℝ (Point d)) z :=
      (hasFDerivAt_id z).const_sub x
    have hcomp := ((hφ.differentiable (by simp) (x - z)).hasFDerivAt).comp z hsub
    rw [partialDeriv, partialDeriv]
    change (fderiv ℝ (φ ∘ fun w => x - w) z) (EuclideanSpace.single i 1) = _
    rw [hcomp.fderiv]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, ContinuousLinearMap.id_apply, map_neg]
  have hpd2 : ∀ i : Fin d, partialDeriv i (partialDeriv i (fun z : Point d => φ (x - z))) y =
      partialDeriv i (partialDeriv i φ) (x - y) := fun i => by
    rw [hpd1 i]
    have hp1_diff : DifferentiableAt ℝ (partialDeriv i φ) (x - y) :=
      (contDiff_partialDeriv (n := 1) i hφ).differentiable (by simp) (x - y)
    have hsub : HasFDerivAt (fun w : Point d => x - w) (-ContinuousLinearMap.id ℝ (Point d)) y :=
      (hasFDerivAt_id y).const_sub x
    have hcomp := (hp1_diff.hasFDerivAt.comp y hsub).neg
    rw [partialDeriv, partialDeriv]
    change (fderiv ℝ (-(partialDeriv i φ ∘ fun w => x - w)) y) (EuclideanSpace.single i 1) = _
    rw [hcomp.fderiv]
    simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      map_neg, neg_neg]
  simp only [lap, hpd2]

private lemma partialDeriv_x_greenEps {d : ℕ} {ε : ℝ} (hε : 0 < ε) (i : Fin d)
    {x y : Point d} (hx : x ∈ innerBall d) (hy : y ∈ unitBall d) :
    partialDeriv i (fun z : Point d => greenEps d ε z y) x =
      partialDeriv i (phiEps d ε) (x - y) -
        (if d = 2 then -(2 * cConst 2) * (refQ x y + ε ^ 2)⁻¹
         else -((d : ℝ) - 2) * cConst d * (refQ x y + ε ^ 2) ^ (-(d : ℝ) / 2)) *
          (‖y‖ ^ 2 * x i - y i) := by
  have hQ_pos : 0 < refQ x y + ε ^ 2 := by
    have := (refQ_bounds hx (ball_subset_closedBall hy |> fun h => by simpa [mem_closedBall] using h)).1
    linarith [sq_nonneg ε]
  have hphi_sub : DifferentiableAt ℝ (fun z : Point d => phiEps d ε (z - y)) x :=
    ((contDiff_phiEps hε).differentiable (by simp) (x - y)).comp x
      ((differentiableAt_id).sub (differentiableAt_const y))
  have href_sym : (fun z : Point d => refHEps d ε z y) = fun z => refHEps d ε y z :=
    funext fun z => by simp only [refHEps, refQ_symm]
  have href_diff : DifferentiableAt ℝ (fun z : Point d => refHEps d ε z y) x := by
    have hQ_cd : ContDiff ℝ ∞ (fun z : Point d => refQ z y + ε ^ 2) :=
      (contDiffOn_refQ_prod.comp (contDiff_id.prodMk contDiff_const)).add contDiff_const
    have hnhds : {z : Point d | refQ z y + ε ^ 2 ≠ 0} ∈ 𝓝 x :=
      (isOpen_ne.preimage hQ_cd.continuous).mem_nhds hQ_pos.ne'
    have hcd : ContDiffAt ℝ 1 (fun z : Point d => refHEps d ε z y) x := by
      unfold refHEps
      split_ifs
      · exact contDiffAt_const.mul ((hQ_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).log hQ_pos.ne')
      · exact contDiffAt_const.mul ((hQ_cd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)).rpow_const_of_ne hQ_pos.ne')
    exact hcd.differentiableAt (by simp)
  have hsub_fd : partialDeriv i (fun z : Point d => greenEps d ε z y) x =
      partialDeriv i (fun z : Point d => phiEps d ε (z - y)) x -
        partialDeriv i (fun z : Point d => refHEps d ε z y) x := by
    rw [partialDeriv, partialDeriv, partialDeriv]
    have h := (hphi_sub.hasFDerivAt.sub href_diff.hasFDerivAt).fderiv
    change (fderiv ℝ ((fun z => phiEps d ε (z - y)) - fun z => refHEps d ε z y) x)
      (EuclideanSpace.single i 1) = _
    rw [h, sub_apply]
  have hterm1 : partialDeriv i (fun z : Point d => phiEps d ε (z - y)) x =
      partialDeriv i (phiEps d ε) (x - y) := by
    have htr : HasFDerivAt (fun z : Point d => z - y) (ContinuousLinearMap.id ℝ (Point d)) x :=
      (hasFDerivAt_id x).sub_const y
    have hcomp := (((contDiff_phiEps hε).differentiable (by simp) (x - y)).hasFDerivAt).comp x htr
    rw [partialDeriv, partialDeriv]
    change (fderiv ℝ (phiEps d ε ∘ fun z => z - y) x) (EuclideanSpace.single i 1) = _
    rw [hcomp.fderiv]
    simp
  have hterm2 : partialDeriv i (fun z : Point d => refHEps d ε z y) x =
      (if d = 2 then -(2 * cConst 2) * (refQ x y + ε ^ 2)⁻¹
       else -((d : ℝ) - 2) * cConst d * (refQ x y + ε ^ 2) ^ (-(d : ℝ) / 2)) *
        (‖y‖ ^ 2 * x i - y i) := by
    rw [href_sym]
    have hQ_pos' : 0 < refQ y x + ε ^ 2 := by rwa [refQ_symm]
    by_cases h2 : d = 2
    · subst h2
      have hfun : (fun z : Point 2 => refHEps 2 ε y z) =
          fun z => -(cConst 2) * Real.log (refQ y z + ε ^ 2) := by ext z; simp [refHEps]
      rw [hfun, if_pos rfl,
        partialDeriv_refQ_comp hQ_pos'
          (h := fun t => -(cConst 2) * Real.log t) (h' := fun t => -(cConst 2) * t⁻¹)
          (fun t ht => (Real.hasDerivAt_log ht.ne').const_mul _) i, refQ_symm]
      ring
    · have hfun : (fun z : Point d => refHEps d ε y z) =
          fun z => cConst d * (refQ y z + ε ^ 2) ^ ((2 - (d : ℝ)) / 2) := by
        ext z; simp [refHEps, h2]
      rw [hfun, if_neg h2,
        partialDeriv_refQ_comp hQ_pos'
          (h := fun t => cConst d * t ^ ((2 - (d : ℝ)) / 2))
          (h' := fun t => cConst d * ((2 - (d : ℝ)) / 2) * t ^ (-(d : ℝ) / 2))
          (fun t ht => by
            have h1 := (Real.hasDerivAt_rpow_const (p := (2 - (d : ℝ)) / 2) (Or.inl ht.ne')).const_mul (cConst d)
            have hval : cConst d * ((2 - (d : ℝ)) / 2 * t ^ ((2 - (d : ℝ)) / 2 - 1)) =
                cConst d * ((2 - (d : ℝ)) / 2) * t ^ (-(d : ℝ) / 2) := by
              have hexp : (2 - (d : ℝ)) / 2 - 1 = -(d : ℝ) / 2 := by ring
              rw [hexp]; ring
            exact hval ▸ h1) i, refQ_symm]
      ring
  rw [hsub_fd, hterm1, hterm2]

private def greenDom (d : ℕ) (z : Point d) : ℝ :=
  if d = 2 then cConst 2 * (Real.log 5 + 4 * ‖z‖ ^ (-(1 / 2 : ℝ)))
  else cConst d * ‖z‖ ^ (2 - (d : ℝ))

private lemma greenDom_nonneg {d : ℕ} (hd : 2 ≤ d) (z : Point d) : 0 ≤ greenDom d z := by
  dsimp [greenDom]; split_ifs
  · have hc2 := cConst_pos (show 2 ≤ 2 by norm_num)
    have hlog : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
    positivity
  · exact mul_nonneg (cConst_pos hd).le (Real.rpow_nonneg (norm_nonneg z) _)

private lemma integrableOn_greenDom {d : ℕ} (hd : 2 ≤ d) :
    IntegrableOn (greenDom d) (ball (0 : Point d) 2) volume := by
  unfold greenDom
  split_ifs with h2
  · subst h2
    have h1 := integrableOn_norm_rpow_ball (d := 2) (α := 3 / 2) (R := 2) (by norm_num) (by norm_num) (by norm_num)
    have heq : (fun z : Point 2 => ‖z‖ ^ ((3 / 2 : ℝ) - (2 : ℕ))) = fun z => ‖z‖ ^ (-(1 / 2 : ℝ)) := by
      ext z; norm_num
    rw [heq] at h1
    exact ((integrableOn_const measure_ball_lt_top.ne).add (h1.const_mul 4)).const_mul (cConst 2)
  · have h1 := integrableOn_norm_rpow_ball (d := d) (α := 2) (R := 2) (by omega) (by norm_num) (by norm_num)
    exact h1.const_mul (cConst d)

private lemma abs_greenEps_le_greenDom {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    {x y : Point d} (hx : x ∈ innerBall d) (hy : y ∈ unitBall d) (hne : x ≠ y) :
    |greenEps d ε x y| ≤ greenDom d (x - y) := by
  have hy_norm : ‖y‖ < 1 := by simpa [unitBall, mem_ball] using hy
  have hQ := refQ_bounds hx hy_norm.le
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have ha_pos : 0 < ‖x - y‖ ^ 2 + ε ^ 2 := by positivity
  have hab : ‖x - y‖ ^ 2 + ε ^ 2 ≤ refQ x y + ε ^ 2 := by linarith [hQ.2.2]
  have hb_le5 : refQ x y + ε ^ 2 ≤ 5 := by nlinarith [hQ.2.1]
  by_cases h2 : d = 2
  · subst h2
    simp only [greenEps, phiEps, refHEps, greenDom, ↓reduceIte]
    have hc2 := cConst_pos (show 2 ≤ 2 by norm_num)
    have hrew : -(cConst 2) * Real.log (‖x - y‖ ^ 2 + ε ^ 2) -
        -(cConst 2) * Real.log (refQ x y + ε ^ 2) =
        cConst 2 * Real.log ((refQ x y + ε ^ 2) / (‖x - y‖ ^ 2 + ε ^ 2)) := by
      rw [Real.log_div (by linarith) ha_pos.ne']; ring
    rw [hrew, abs_mul, abs_of_pos hc2,
      abs_of_nonneg (Real.log_nonneg ((one_le_div ha_pos).mpr hab))]
    refine mul_le_mul_of_nonneg_left ?_ hc2.le
    have hratio : (refQ x y + ε ^ 2) / (‖x - y‖ ^ 2 + ε ^ 2) ≤ 5 / ‖x - y‖ ^ 2 := by
      calc (refQ x y + ε ^ 2) / (‖x - y‖ ^ 2 + ε ^ 2)
          ≤ 5 / (‖x - y‖ ^ 2 + ε ^ 2) := div_le_div_of_nonneg_right hb_le5 ha_pos.le
        _ ≤ 5 / ‖x - y‖ ^ 2 := div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hxy_pos)
            (by linarith [sq_nonneg ε])
    calc Real.log ((refQ x y + ε ^ 2) / (‖x - y‖ ^ 2 + ε ^ 2))
        ≤ Real.log (5 / ‖x - y‖ ^ 2) :=
          Real.log_le_log (div_pos (by linarith) ha_pos) hratio
      _ = Real.log 5 + 4 * Real.log (‖x - y‖ ^ (-(1 / 2 : ℝ))) := by
          rw [Real.log_div (by norm_num) (sq_pos_of_pos hxy_pos).ne', Real.log_pow,
            Real.log_rpow hxy_pos]
          push_cast; ring
      _ ≤ Real.log 5 + 4 * ‖x - y‖ ^ (-(1 / 2 : ℝ)) := by
          have hlog1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxy_pos (-(1 / 2 : ℝ)))
          linarith
  · simp only [greenEps, phiEps, refHEps, greenDom, h2, ↓reduceIte]
    have hc := cConst_pos hd
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
    have hge0 : 0 ≤ cConst d * (‖x - y‖ ^ 2 + ε ^ 2) ^ ((2 - (d : ℝ)) / 2) -
        cConst d * (refQ x y + ε ^ 2) ^ ((2 - (d : ℝ)) / 2) := by
      have h1 : (refQ x y + ε ^ 2) ^ ((2 - (d : ℝ)) / 2) ≤
          (‖x - y‖ ^ 2 + ε ^ 2) ^ ((2 - (d : ℝ)) / 2) :=
        Real.rpow_le_rpow_of_nonpos ha_pos hab (by linarith)
      nlinarith
    rw [abs_of_nonneg hge0]
    have h2' : 0 ≤ cConst d * (refQ x y + ε ^ 2) ^ ((2 - (d : ℝ)) / 2) :=
      mul_nonneg hc.le (Real.rpow_nonneg (by linarith) _)
    have hpow : (‖x - y‖ ^ 2 + ε ^ 2) ^ ((2 - (d : ℝ)) / 2) ≤ ‖x - y‖ ^ (2 - (d : ℝ)) := by
      calc (‖x - y‖ ^ 2 + ε ^ 2) ^ ((2 - (d : ℝ)) / 2)
          ≤ (‖x - y‖ ^ 2) ^ ((2 - (d : ℝ)) / 2) :=
            Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hxy_pos) (by linarith [sq_nonneg ε]) (by linarith)
        _ = ‖x - y‖ ^ (2 - (d : ℝ)) := by
            rw [← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hxy_pos.le]
            congr 1; push_cast; ring
    nlinarith

private lemma abs_greenSing_le_greenDom {d : ℕ} (hd : 2 ≤ d)
    {x y : Point d} (hx : x ∈ innerBall d) (hy : y ∈ unitBall d) (hne : x ≠ y) :
    |greenSing d x y| ≤ greenDom d (x - y) := by
  have heq : greenSing d x y = greenEps d 0 x y := by
    have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    simp only [greenSing, greenEps, phiSing, phiEps, refHSing, refHEps, sq, mul_zero, add_zero]
    split_ifs
    · rfl
    · congr 2
      rw [← sq, ← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hxy_pos.le]
      congr 1; push_cast; ring
  rw [heq]
  exact abs_greenEps_le_greenDom hd le_rfl zero_le_one hx hy hne

private def gradDomConst (d : ℕ) : ℝ :=
  if d = 2 then 2 * cConst 2 + 32 * cConst 2
  else ((d : ℝ) - 2) * cConst d * (1 + (4 : ℝ) ^ ((d : ℝ) / 2) * 2 * (2 : ℝ) ^ ((d : ℝ) - 1))

private lemma gradDomConst_pos {d : ℕ} (hd : 2 ≤ d) : 0 < gradDomConst d := by
  dsimp [gradDomConst]; split_ifs
  · have := cConst_pos (show 2 ≤ 2 by norm_num); positivity
  · have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
    exact mul_pos (mul_pos (by linarith) (cConst_pos hd)) (by positivity)

private lemma abs_partialDeriv_x_greenEps_le {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) (i : Fin d)
    {x y : Point d} (hx : x ∈ innerBall d) (hy : y ∈ unitBall d) (hne : x ≠ y) :
    |partialDeriv i (fun z : Point d => greenEps d ε z y) x| ≤
      gradDomConst d * ‖x - y‖ ^ (1 - (d : ℝ)) := by
  rw [partialDeriv_x_greenEps hε i hx hy]
  have hx_lt : ‖x‖ < 1 / 2 := by simpa [innerBall, mem_ball] using hx
  have hy_lt : ‖y‖ < 1 := by simpa [unitBall, mem_ball] using hy
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hxy_lt2 : ‖x - y‖ < 2 := by
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ < 2 := by linarith
  have hQ_ge : 1 / 4 ≤ refQ x y := (refQ_bounds hx hy_lt.le).1
  have hvec_le : |‖y‖ ^ 2 * x i - y i| ≤ 2 := by
    have hxi : |x i| ≤ 1 / 2 := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i) hx_lt.le
    have hyi : |y i| ≤ 1 := le_trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le y i) hy_lt.le
    have hy2 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg y]
    calc |‖y‖ ^ 2 * x i - y i| ≤ |‖y‖ ^ 2 * x i| + |y i| := abs_sub _ _
      _ = ‖y‖ ^ 2 * |x i| + |y i| := by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      _ ≤ 1 * (1 / 2) + 1 := add_le_add (mul_le_mul hy2 hxi (abs_nonneg _) zero_le_one) hyi
      _ ≤ 2 := by norm_num
  have h1_le_rpow : (1 : ℝ) ≤ (2 : ℝ) ^ ((d : ℝ) - 1) * ‖x - y‖ ^ (1 - (d : ℝ)) := by
    have hpow : (2 : ℝ) ^ (1 - (d : ℝ)) ≤ ‖x - y‖ ^ (1 - (d : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hxy_pos hxy_lt2.le (by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith)
    calc (1 : ℝ) = (2 : ℝ) ^ ((d : ℝ) - 1) * (2 : ℝ) ^ (1 - (d : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; ring_nf; simp
      _ ≤ (2 : ℝ) ^ ((d : ℝ) - 1) * ‖x - y‖ ^ (1 - (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  have ht1 : |partialDeriv i (phiEps d ε) (x - y)| ≤
      (if d = 2 then 2 * cConst 2 else ((d : ℝ) - 2) * cConst d) * ‖x - y‖ ^ (1 - (d : ℝ)) := by
    have hle_grad : |partialDeriv i (phiEps d ε) (x - y)| ≤ ‖gradient (phiEps d ε) (x - y)‖ := by
      rw [← gradient_apply]
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (gradient (phiEps d ε) (x - y)) i
    refine hle_grad.trans ?_
    rw [norm_gradient_phiEps hd hε (x - y)]
    split_ifs with h2
    · subst h2
      have hc2 := cConst_pos (show 2 ≤ 2 by norm_num)
      have hinv : (‖x - y‖ ^ 2 + ε ^ 2)⁻¹ ≤ (‖x - y‖ ^ 2)⁻¹ :=
        inv_anti₀ (sq_pos_of_pos hxy_pos) (by linarith [sq_nonneg ε])
      calc 2 * cConst 2 * (‖x - y‖ ^ 2 + ε ^ 2)⁻¹ * ‖x - y‖
          ≤ 2 * cConst 2 * (‖x - y‖ ^ 2)⁻¹ * ‖x - y‖ := by gcongr
        _ = 2 * cConst 2 * ‖x - y‖ ^ (1 - (2 : ℕ) : ℝ) := by
            rw [show (1 - (2 : ℕ) : ℝ) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
            have : ‖x - y‖ ≠ 0 := hxy_pos.ne'; field_simp
    · have hc := cConst_pos hd
      have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
      have hrpow : (‖x - y‖ ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2) ≤ (‖x - y‖ ^ 2) ^ (-(d : ℝ) / 2) :=
        Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hxy_pos) (by linarith [sq_nonneg ε]) (by linarith)
      have hsimp : (‖x - y‖ ^ 2) ^ (-(d : ℝ) / 2) * ‖x - y‖ = ‖x - y‖ ^ (1 - (d : ℝ)) := by
        rw [← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hxy_pos.le, ← Real.rpow_add_one hxy_pos.ne']
        congr 1; push_cast; ring
      calc ((d : ℝ) - 2) * cConst d * (‖x - y‖ ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2) * ‖x - y‖
          ≤ ((d : ℝ) - 2) * cConst d * (‖x - y‖ ^ 2) ^ (-(d : ℝ) / 2) * ‖x - y‖ := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrpow (by nlinarith)) (norm_nonneg _)
        _ = ((d : ℝ) - 2) * cConst d * ‖x - y‖ ^ (1 - (d : ℝ)) := by rw [mul_assoc, hsimp]
  by_cases h2 : d = 2
  · subst h2
    simp only [↓reduceIte] at ht1
    have hc2 := cConst_pos (show 2 ≤ 2 by norm_num)
    have hinv : (refQ x y + ε ^ 2)⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (by linarith [sq_nonneg ε]) (by norm_num)]; linarith [sq_nonneg ε]
    have ht2 : |-(2 * cConst 2) * (refQ x y + ε ^ 2)⁻¹ * (‖y‖ ^ 2 * x i - y i)| ≤
        32 * cConst 2 * ‖x - y‖ ^ (1 - (2 : ℕ) : ℝ) := by
      have h1 : |-(2 * cConst 2) * (refQ x y + ε ^ 2)⁻¹ * (‖y‖ ^ 2 * x i - y i)| ≤ 16 * cConst 2 := by
        rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity),
          abs_of_pos (inv_pos.mpr (by linarith [sq_nonneg ε]))]
        calc 2 * cConst 2 * (refQ x y + ε ^ 2)⁻¹ * |‖y‖ ^ 2 * x i - y i|
            ≤ 2 * cConst 2 * 4 * 2 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hinv (by positivity)) hvec_le
                (abs_nonneg _) (by positivity)
          _ = 16 * cConst 2 := by ring
      have h2_le : (1 : ℝ) ≤ 2 * ‖x - y‖ ^ (1 - (2 : ℕ) : ℝ) := by
        have h2eq : (2 : ℝ) ^ (((2 : ℕ) : ℝ) - 1) = 2 := by norm_num
        rwa [h2eq] at h1_le_rpow
      calc |-(2 * cConst 2) * (refQ x y + ε ^ 2)⁻¹ * (‖y‖ ^ 2 * x i - y i)|
          ≤ 16 * cConst 2 * 1 := by linarith
        _ ≤ 16 * cConst 2 * (2 * ‖x - y‖ ^ (1 - (2 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left h2_le (by positivity)
        _ = 32 * cConst 2 * ‖x - y‖ ^ (1 - (2 : ℕ) : ℝ) := by ring
    simp only [↓reduceIte]
    calc |partialDeriv i (phiEps 2 ε) (x - y) -
            -(2 * cConst 2) * (refQ x y + ε ^ 2)⁻¹ * (‖y‖ ^ 2 * x i - y i)|
        ≤ |partialDeriv i (phiEps 2 ε) (x - y)| +
            |-(2 * cConst 2) * (refQ x y + ε ^ 2)⁻¹ * (‖y‖ ^ 2 * x i - y i)| := abs_sub _ _
      _ ≤ 2 * cConst 2 * ‖x - y‖ ^ (1 - (2 : ℕ) : ℝ) +
            32 * cConst 2 * ‖x - y‖ ^ (1 - (2 : ℕ) : ℝ) := add_le_add ht1 ht2
      _ = gradDomConst 2 * ‖x - y‖ ^ (1 - (2 : ℕ) : ℝ) := by simp [gradDomConst]; ring
  · simp only [if_neg h2] at ht1 ⊢
    have hc := cConst_pos hd
    have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
    have hrpow : (refQ x y + ε ^ 2) ^ (-(d : ℝ) / 2) ≤ (4 : ℝ) ^ ((d : ℝ) / 2) := by
      calc (refQ x y + ε ^ 2) ^ (-(d : ℝ) / 2)
          ≤ (1 / 4 : ℝ) ^ (-(d : ℝ) / 2) :=
            Real.rpow_le_rpow_of_nonpos (by norm_num) (by linarith [sq_nonneg ε]) (by linarith)
        _ = (4 : ℝ) ^ ((d : ℝ) / 2) := by
            rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)]; ring_nf
    have hcoeff_nn : 0 ≤ ((d : ℝ) - 2) * cConst d := by nlinarith
    have ht2 : |-((d : ℝ) - 2) * cConst d * (refQ x y + ε ^ 2) ^ (-(d : ℝ) / 2) * (‖y‖ ^ 2 * x i - y i)| ≤
        ((d : ℝ) - 2) * cConst d * ((4 : ℝ) ^ ((d : ℝ) / 2) * 2 * (2 : ℝ) ^ ((d : ℝ) - 1)) *
          ‖x - y‖ ^ (1 - (d : ℝ)) := by
      have h1 : |-((d : ℝ) - 2) * cConst d * (refQ x y + ε ^ 2) ^ (-(d : ℝ) / 2) * (‖y‖ ^ 2 * x i - y i)| ≤
          ((d : ℝ) - 2) * cConst d * (4 : ℝ) ^ ((d : ℝ) / 2) * 2 := by
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < (d : ℝ) - 2),
          abs_of_pos hc, abs_of_pos (Real.rpow_pos_of_pos (by linarith [sq_nonneg ε]) _)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hrpow hcoeff_nn) hvec_le
          (abs_nonneg _) (mul_nonneg hcoeff_nn (by positivity))
      calc |-((d : ℝ) - 2) * cConst d * (refQ x y + ε ^ 2) ^ (-(d : ℝ) / 2) * (‖y‖ ^ 2 * x i - y i)|
          ≤ ((d : ℝ) - 2) * cConst d * (4 : ℝ) ^ ((d : ℝ) / 2) * 2 * 1 := by linarith
        _ ≤ ((d : ℝ) - 2) * cConst d * (4 : ℝ) ^ ((d : ℝ) / 2) * 2 *
              ((2 : ℝ) ^ ((d : ℝ) - 1) * ‖x - y‖ ^ (1 - (d : ℝ))) :=
            mul_le_mul_of_nonneg_left h1_le_rpow (mul_nonneg (mul_nonneg hcoeff_nn (by positivity)) (by norm_num))
        _ = ((d : ℝ) - 2) * cConst d * ((4 : ℝ) ^ ((d : ℝ) / 2) * 2 * (2 : ℝ) ^ ((d : ℝ) - 1)) *
              ‖x - y‖ ^ (1 - (d : ℝ)) := by ring
    calc |partialDeriv i (phiEps d ε) (x - y) -
            -((d : ℝ) - 2) * cConst d * (refQ x y + ε ^ 2) ^ (-(d : ℝ) / 2) * (‖y‖ ^ 2 * x i - y i)|
        ≤ |partialDeriv i (phiEps d ε) (x - y)| +
            |-((d : ℝ) - 2) * cConst d * (refQ x y + ε ^ 2) ^ (-(d : ℝ) / 2) * (‖y‖ ^ 2 * x i - y i)| :=
          abs_sub _ _
      _ ≤ ((d : ℝ) - 2) * cConst d * ‖x - y‖ ^ (1 - (d : ℝ)) +
            ((d : ℝ) - 2) * cConst d * ((4 : ℝ) ^ ((d : ℝ) / 2) * 2 * (2 : ℝ) ^ ((d : ℝ) - 1)) *
              ‖x - y‖ ^ (1 - (d : ℝ)) := add_le_add ht1 ht2
      _ = gradDomConst d * ‖x - y‖ ^ (1 - (d : ℝ)) := by dsimp [gradDomConst]; rw [if_neg h2]; ring

private lemma tendsto_greenEps {d : ℕ} {x y : Point d} (hx : x ∈ innerBall d) (hy : y ∈ unitBall d)
    (hne : x ≠ y) :
    Tendsto (fun ε : ℝ => greenEps d ε x y) (𝓝[>] 0) (𝓝 (greenSing d x y)) := by
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hQ_pos : 0 < refQ x y := by
    have := (refQ_bounds hx (ball_subset_closedBall hy |> fun h => by simpa [mem_closedBall] using h)).1
    linarith
  have hsq_lim : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    have h := ((continuous_pow 2 : Continuous (fun ε : ℝ => ε ^ 2)).tendsto (0 : ℝ))
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) h
  have ha_lim : Tendsto (fun ε : ℝ => ‖x - y‖ ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 (‖x - y‖ ^ 2)) := by
    simpa using tendsto_const_nhds.add hsq_lim
  have hb_lim : Tendsto (fun ε : ℝ => refQ x y + ε ^ 2) (𝓝[>] 0) (𝓝 (refQ x y)) := by
    simpa using tendsto_const_nhds.add hsq_lim
  unfold greenEps phiEps refHEps greenSing phiSing refHSing
  split_ifs
  · exact (tendsto_const_nhds.mul ((Real.continuousAt_log (sq_pos_of_pos hxy_pos).ne').tendsto.comp ha_lim)).sub
      (tendsto_const_nhds.mul ((Real.continuousAt_log hQ_pos.ne').tendsto.comp hb_lim))
  · have hpow_eq : (‖x - y‖ ^ 2) ^ ((2 - (d : ℝ)) / 2) = ‖x - y‖ ^ (2 - (d : ℝ)) := by
      rw [← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hxy_pos.le]; congr 1; push_cast; ring
    have h1 : Tendsto (fun ε : ℝ => cConst d * (‖x - y‖ ^ 2 + ε ^ 2) ^ ((2 - (d : ℝ)) / 2))
        (𝓝[>] 0) (𝓝 (cConst d * (‖x - y‖ ^ 2) ^ ((2 - (d : ℝ)) / 2))) :=
      tendsto_const_nhds.mul
        ((Real.continuousAt_rpow_const (‖x - y‖ ^ 2) ((2 - (d : ℝ)) / 2)
          (Or.inl (sq_pos_of_pos hxy_pos).ne')).tendsto.comp ha_lim)
    rw [hpow_eq] at h1
    exact h1.sub (tendsto_const_nhds.mul
      ((Real.continuousAt_rpow_const (refQ x y) ((2 - (d : ℝ)) / 2)
        (Or.inl hQ_pos.ne')).tendsto.comp hb_lim))

private lemma tendsto_partialDeriv_x_greenEps {d : ℕ} (i : Fin d) {x y : Point d}
    (hx : x ∈ innerBall d) (hy : y ∈ unitBall d) (hne : x ≠ y) :
    Tendsto (fun ε : ℝ => partialDeriv i (fun z : Point d => greenEps d ε z y) x)
      (𝓝[>] 0) (𝓝 (gradXGreenSing d x y i)) := by
  have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hQ_pos : 0 < refQ x y := by
    have := (refQ_bounds hx (ball_subset_closedBall hy |> fun h => by simpa [mem_closedBall] using h)).1
    linarith
  have hsq_lim : Tendsto (fun ε : ℝ => ε ^ 2) (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
    have h := ((continuous_pow 2 : Continuous (fun ε : ℝ => ε ^ 2)).tendsto (0 : ℝ))
    simpa using tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) h
  have ha_lim : Tendsto (fun ε : ℝ => ‖x - y‖ ^ 2 + ε ^ 2) (𝓝[>] 0) (𝓝 (‖x - y‖ ^ 2)) := by
    simpa using tendsto_const_nhds.add hsq_lim
  have hb_lim : Tendsto (fun ε : ℝ => refQ x y + ε ^ 2) (𝓝[>] 0) (𝓝 (refQ x y)) := by
    simpa using tendsto_const_nhds.add hsq_lim
  have hev : (fun ε : ℝ => partialDeriv i (fun z : Point d => greenEps d ε z y) x) =ᶠ[𝓝[>] 0]
      fun ε => partialDeriv i (phiEps d ε) (x - y) -
        (if d = 2 then -(2 * cConst 2) * (refQ x y + ε ^ 2)⁻¹
         else -((d : ℝ) - 2) * cConst d * (refQ x y + ε ^ 2) ^ (-(d : ℝ) / 2)) *
          (‖y‖ ^ 2 * x i - y i) :=
    Filter.mem_of_superset self_mem_nhdsWithin fun ε hε => partialDeriv_x_greenEps hε i hx hy
  rw [tendsto_congr' hev]
  have hlim_eq : gradXGreenSing d x y i =
      ((if d = 2 then -(2 * cConst 2) * (‖x - y‖ ^ 2)⁻¹
        else -((d : ℝ) - 2) * cConst d * ‖x - y‖ ^ (-(d : ℝ))) * (x i - y i)) -
      ((if d = 2 then -(2 * cConst 2) * (refQ x y)⁻¹
        else -((d : ℝ) - 2) * cConst d * (refQ x y) ^ (-(d : ℝ) / 2)) * (‖y‖ ^ 2 * x i - y i)) := by
    simp only [gradXGreenSing, gradPhiSing, gradXRefHSing, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [hlim_eq]
  have h1_ev : (fun ε : ℝ => partialDeriv i (phiEps d ε) (x - y)) =ᶠ[𝓝[>] 0]
      fun ε => (if d = 2 then -(2 * cConst 2) * (‖x - y‖ ^ 2 + ε ^ 2)⁻¹
        else -((d : ℝ) - 2) * cConst d * (‖x - y‖ ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2)) * (x i - y i) :=
    Filter.mem_of_superset self_mem_nhdsWithin fun ε hε => by
      show partialDeriv i (phiEps d ε) (x - y) = _
      rw [partialDeriv_phiEps hε i (x - y), PiLp.sub_apply]
      split_ifs <;> ring
  refine (Tendsto.congr' h1_ev.symm ?_).sub ?_
  · split_ifs
    · exact ((tendsto_const_nhds.mul (ha_lim.inv₀ (sq_pos_of_pos hxy_pos).ne')).mul tendsto_const_nhds)
    · have hpow_eq : (‖x - y‖ ^ 2) ^ (-(d : ℝ) / 2) = ‖x - y‖ ^ (-(d : ℝ)) := by
        rw [← Real.rpow_natCast ‖x - y‖ 2, ← Real.rpow_mul hxy_pos.le]; congr 1; push_cast; ring
      have h : Tendsto (fun ε : ℝ =>
          (-((d : ℝ) - 2) * cConst d * (‖x - y‖ ^ 2 + ε ^ 2) ^ (-(d : ℝ) / 2)) * (x i - y i))
          (𝓝[>] 0) (𝓝 ((-((d : ℝ) - 2) * cConst d * (‖x - y‖ ^ 2) ^ (-(d : ℝ) / 2)) * (x i - y i))) :=
        (tendsto_const_nhds.mul
          ((Real.continuousAt_rpow_const (‖x - y‖ ^ 2) (-(d : ℝ) / 2)
            (Or.inl (sq_pos_of_pos hxy_pos).ne')).tendsto.comp ha_lim)).mul tendsto_const_nhds
      rwa [hpow_eq] at h
  · split_ifs
    · exact ((tendsto_const_nhds.mul (hb_lim.inv₀ hQ_pos.ne')).mul tendsto_const_nhds)
    · exact ((tendsto_const_nhds.mul
        ((Real.continuousAt_rpow_const (refQ x y) (-(d : ℝ) / 2)
          (Or.inl hQ_pos.ne')).tendsto.comp hb_lim)).mul
        tendsto_const_nhds)

private lemma norm_gradXGreenSing_le {d : ℕ} (hd : 2 ≤ d)
    {x y : Point d} (hx : x ∈ innerBall d) (hy : y ∈ unitBall d) (hne : x ≠ y) :
    ‖gradXGreenSing d x y‖ ≤ Real.sqrt (d : ℝ) * gradDomConst d * ‖x - y‖ ^ (1 - (d : ℝ)) := by
  have hcoord : ∀ i : Fin d, |gradXGreenSing d x y i| ≤ gradDomConst d * ‖x - y‖ ^ (1 - (d : ℝ)) := fun i => by
    have hlim := (tendsto_partialDeriv_x_greenEps i hx hy hne).abs
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact abs_partialDeriv_x_greenEps_le hd hε i hx hy hne
  have hsq : ‖gradXGreenSing d x y‖ ^ 2 ≤ (Real.sqrt (d : ℝ) * gradDomConst d * ‖x - y‖ ^ (1 - (d : ℝ))) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin d, ‖gradXGreenSing d x y i‖ ^ 2
        ≤ ∑ _i : Fin d, (gradDomConst d * ‖x - y‖ ^ (1 - (d : ℝ))) ^ 2 :=
          Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hcoord i) 2
      _ = (d : ℝ) * (gradDomConst d * ‖x - y‖ ^ (1 - (d : ℝ))) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (Real.sqrt (d : ℝ) * gradDomConst d * ‖x - y‖ ^ (1 - (d : ℝ))) ^ 2 := by
          rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
  have hrhs_nn : 0 ≤ Real.sqrt (d : ℝ) * gradDomConst d * ‖x - y‖ ^ (1 - (d : ℝ)) :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (gradDomConst_pos hd).le) (Real.rpow_nonneg (norm_nonneg _) _)
  nlinarith [norm_nonneg (gradXGreenSing d x y)]

/-- Product integrability of `(x, y) ↦ K (x - y) * |f y|` on `innerBall d × unitBall d`. -/
private lemma integrable_prod_kernel_mul {d : ℕ} {K : Point d → ℝ} {f : Point d → ℝ}
    (hK_meas : Measurable K) (hK_nn : ∀ z, 0 ≤ K z) (hK_int : IntegrableOn K (ball (0 : Point d) 2) volume)
    (hf_int : IntegrableOn f (unitBall d) volume) :
    Integrable (fun p : Point d × Point d => K (p.1 - p.2) * |f p.2|)
      ((volume.restrict (innerBall d)).prod (volume.restrict (unitBall d))) := by
  let μ1 : Measure (Point d) := volume.restrict (innerBall d)
  let μ2 : Measure (Point d) := volume.restrict (unitBall d)
  have hmeas : AEStronglyMeasurable (fun p : Point d × Point d => K (p.1 - p.2) * |f p.2|) (μ1.prod μ2) :=
    (hK_meas.comp (continuous_fst.sub continuous_snd).measurable).aestronglyMeasurable.mul
      hf_int.abs.aestronglyMeasurable.comp_snd
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun p => mul_nonneg (hK_nn _) (abs_nonneg _))]
  have hmeas_enn : AEMeasurable (fun p : Point d × Point d => ENNReal.ofReal (K (p.1 - p.2) * |f p.2|))
      (μ1.prod μ2) := hmeas.aemeasurable.ennreal_ofReal
  rw [lintegral_prod_symm _ hmeas_enn]
  have hinner_le : ∀ y ∈ unitBall d,
      (∫⁻ x in innerBall d, ENNReal.ofReal (K (x - y) * |f y|)) ≤
        ENNReal.ofReal |f y| * ∫⁻ z in ball (0 : Point d) 2, ENNReal.ofReal (K z) := fun y hy => by
    have h1 : (∫⁻ x in innerBall d, ENNReal.ofReal (K (x - y) * |f y|)) =
        ENNReal.ofReal |f y| * ∫⁻ x in innerBall d, ENNReal.ofReal (K (x - y)) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_congr_fun (measurableSet_innerBall d) fun x _ => ?_
      rw [mul_comm, ENNReal.ofReal_mul (abs_nonneg _)]
    rw [h1]
    have htr : (∫⁻ x in innerBall d, ENNReal.ofReal (K (x - y))) =
        ∫⁻ z in ((· - y) '' innerBall d), ENNReal.ofReal (K z) := by
      have hmp : MeasurePreserving (fun x : Point d => x - y) volume volume :=
        measurePreserving_sub_right volume y
      have hpre : (fun x : Point d => x - y) ⁻¹' ((· - y) '' innerBall d) = innerBall d := by
        ext x; simp
      conv_lhs => rw [← hpre]
      exact (hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.subRight y).measurableEmbedding
        (fun z => ENNReal.ofReal (K z)) ((· - y) '' innerBall d))
    rw [htr]
    refine mul_le_mul_of_nonneg_left (lintegral_mono_set fun z hz => ?_) (bot_le)
    rcases hz with ⟨x, hx, rfl⟩
    have hx_lt : ‖x‖ < 1 / 2 := by simpa [innerBall, mem_ball] using hx
    have hy_lt : ‖y‖ < 1 := by simpa [unitBall, mem_ball] using hy
    simp only [mem_ball, dist_zero_right]
    calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ < 2 := by linarith
  calc (∫⁻ y in unitBall d, ∫⁻ x in innerBall d, ENNReal.ofReal (K (x - y) * |f y|))
      ≤ ∫⁻ y in unitBall d, ENNReal.ofReal |f y| * ∫⁻ z in ball (0 : Point d) 2, ENNReal.ofReal (K z) :=
        setLIntegral_mono_ae ((hf_int.abs.aemeasurable.ennreal_ofReal).mul_const _)
          (ae_of_all _ fun y hy => hinner_le y hy)
    _ = (∫⁻ y in unitBall d, ENNReal.ofReal |f y|) *
          ∫⁻ z in ball (0 : Point d) 2, ENNReal.ofReal (K z) :=
        lintegral_mul_const'' _ hf_int.abs.aemeasurable.ennreal_ofReal
    _ < ⊤ := by
        have h1 : (∫⁻ y in unitBall d, ENNReal.ofReal |f y|) < ⊤ := by
          have := hf_int.abs.2
          rwa [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ => abs_nonneg _)] at this
        have h2 : (∫⁻ z in ball (0 : Point d) 2, ENNReal.ofReal (K z)) < ⊤ := by
          have := hK_int.2
          rwa [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun z => hK_nn z)] at this
        exact ENNReal.mul_lt_top h1 h2

private lemma ae_ne_prod_inner_unit {d : ℕ} (hd : 1 ≤ d) :
    ∀ᵐ p : Point d × Point d ∂((volume.restrict (innerBall d)).prod (volume.restrict (unitBall d))),
      p.1 ≠ p.2 := by
  have : Nontrivial (Point d) := nontrivial_point hd
  have hmeas : MeasurableSet {p : Point d × Point d | p.1 ≠ p.2} :=
    (isClosed_eq continuous_fst continuous_snd).isOpen_compl.measurableSet
  rw [Measure.ae_prod_iff_ae_ae hmeas]
  refine ae_of_all _ fun x => ?_
  rw [ae_iff]
  refine measure_mono_null (t := {x}) (fun y hy => by simpa using hy) ?_
  exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by rw [measure_singleton])) bot_le

/-! ### Module 4d: Green representation theorems for `u` and `g` (`d ≥ 2`) -/

private lemma measurable_greenSing (d : ℕ) :
    Measurable (fun p : Point d × Point d => greenSing d p.1 p.2) := by
  have h1 : Measurable (fun p : Point d × Point d => ‖p.1 - p.2‖) :=
    (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable
  have hQ : Measurable (fun p : Point d × Point d => refQ p.1 p.2) :=
    contDiffOn_refQ_prod.continuous.measurable
  unfold greenSing phiSing refHSing
  split_ifs
  · exact (measurable_const.mul (Real.measurable_log.comp (h1.pow_const 2))).sub
      (measurable_const.mul (Real.measurable_log.comp hQ))
  · exact (measurable_const.mul (h1.pow_const _)).sub
      (measurable_const.mul (hQ.pow_const _))

private lemma measurable_gradXGreenSing (d : ℕ) (i : Fin d) :
    Measurable (fun p : Point d × Point d => gradXGreenSing d p.1 p.2 i) := by
  have h1 : Measurable (fun p : Point d × Point d => ‖p.1 - p.2‖) :=
    (continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable
  have hQ : Measurable (fun p : Point d × Point d => refQ p.1 p.2) :=
    contDiffOn_refQ_prod.continuous.measurable
  have hx : Measurable (fun p : Point d × Point d => p.1 i) :=
    ((EuclideanSpace.proj i : Point d →L[ℝ] ℝ).continuous.comp continuous_fst).measurable
  have hy : Measurable (fun p : Point d × Point d => p.2 i) :=
    ((EuclideanSpace.proj i : Point d →L[ℝ] ℝ).continuous.comp continuous_snd).measurable
  have hny : Measurable (fun p : Point d × Point d => ‖p.2‖ ^ 2) :=
    ((continuous_norm.comp continuous_snd).pow 2).measurable
  have heq : (fun p : Point d × Point d => gradXGreenSing d p.1 p.2 i) =
      fun p => (if d = 2 then -(2 * cConst 2) * (‖p.1 - p.2‖ ^ 2)⁻¹
        else -((d : ℝ) - 2) * cConst d * ‖p.1 - p.2‖ ^ (-(d : ℝ))) * (p.1 i - p.2 i) -
      (if d = 2 then -(2 * cConst 2) * (refQ p.1 p.2)⁻¹
        else -((d : ℝ) - 2) * cConst d * (refQ p.1 p.2) ^ (-(d : ℝ) / 2)) *
        (‖p.2‖ ^ 2 * p.1 i - p.2 i) := by
    ext p
    simp only [gradXGreenSing, gradPhiSing, gradXRefHSing, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
  rw [heq]
  split_ifs
  · exact ((measurable_const.mul (h1.pow_const 2).inv).mul (hx.sub hy)).sub
      ((measurable_const.mul hQ.inv).mul ((hny.mul hx).sub hy))
  · exact ((measurable_const.mul (h1.pow_const _)).mul (hx.sub hy)).sub
      ((measurable_const.mul (hQ.pow_const _)).mul ((hny.mul hx).sub hy))

private lemma measurable_greenDom (d : ℕ) : Measurable (greenDom d) := by
  unfold greenDom
  split_ifs
  · exact measurable_const.mul (measurable_const.add (measurable_const.mul (continuous_norm.measurable.pow_const _)))
  · exact measurable_const.mul (continuous_norm.measurable.pow_const _)

private lemma lap_sub_on_open {d : ℕ} {U : Set (Point d)} (hU : IsOpen U) {a b : Point d → ℝ}
    (ha : ContDiffOn ℝ 2 a U) (hb : ContDiffOn ℝ 2 b U) {y : Point d} (hy : y ∈ U) :
    lap (fun z => a z - b z) y = lap a y - lap b y := by
  have hterm : ∀ i : Fin d,
      partialDeriv i (partialDeriv i (fun z => a z - b z)) y =
        partialDeriv i (partialDeriv i a) y - partialDeriv i (partialDeriv i b) y := fun i => by
    have hpd_ev : partialDeriv i (fun z => a z - b z) =ᶠ[𝓝 y]
        fun z => partialDeriv i a z - partialDeriv i b z := by
      filter_upwards [hU.mem_nhds hy] with z hz
      have ha1 : DifferentiableAt ℝ a z := (ha.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
      have hb1 : DifferentiableAt ℝ b z := (hb.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
      rw [partialDeriv, partialDeriv, partialDeriv]
      change (fderiv ℝ (a - b) z) (EuclideanSpace.single i 1) = _
      rw [(ha1.hasFDerivAt.sub hb1.hasFDerivAt).fderiv, sub_apply]
    have hpa1 : DifferentiableAt ℝ (partialDeriv i a) y :=
      ((contDiffOn_partialDeriv (n := 1) i hU ha).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    have hpb1 : DifferentiableAt ℝ (partialDeriv i b) y :=
      ((contDiffOn_partialDeriv (n := 1) i hU hb).contDiffAt (hU.mem_nhds hy)).differentiableAt (by simp)
    rw [partialDeriv, hpd_ev.fderiv_eq, partialDeriv, partialDeriv]
    change (fderiv ℝ (partialDeriv i a - partialDeriv i b) y) (EuclideanSpace.single i 1) = _
    rw [(hpa1.hasFDerivAt.sub hpb1.hasFDerivAt).fderiv, sub_apply]
  simp only [lap, hterm, Finset.sum_sub_distrib]

private lemma lap_refHEps_formula {d : ℕ} {ε : ℝ} {x y : Point d}
    (hx : x ∈ innerBall d) (hy : y ∈ unitBall d) :
    lap (refHEps d ε x) y =
      if d = 2 then -(4 * cConst 2 * ‖x‖ ^ 2 * ((refQ x y + ε ^ 2) ^ 2)⁻¹ * ε ^ 2)
      else -((d : ℝ) * ((d : ℝ) - 2) * cConst d * ‖x‖ ^ 2 *
        (refQ x y + ε ^ 2) ^ (-((d : ℝ) + 2) / 2) * ε ^ 2) := by
  have hy32 : y ∈ ball (0 : Point d) (3 / 2) := ball_subset_ball (by norm_num) hy
  have hs_pos : 0 < refQ x y + ε ^ 2 := by
    have := (refQ_bounds hx (ball_subset_closedBall hy |> fun h => by simpa [mem_closedBall] using h)).1
    linarith [sq_nonneg ε]
  by_cases h2 : d = 2
  · subst h2
    have hfun : (fun z : Point 2 => refHEps 2 ε x z) =
        fun z => -(cConst 2) * Real.log (refQ x z + ε ^ 2) := by ext z; simp [refHEps]
    rw [show refHEps 2 ε x = fun z => -(cConst 2) * Real.log (refQ x z + ε ^ 2) from hfun,
      if_pos rfl,
      lap_refQ_comp (ε := ε) hx hy32
        (h := fun t => -(cConst 2) * Real.log t) (h' := fun t => -(cConst 2) * t⁻¹)
        (h'' := fun t => cConst 2 * (t ^ 2)⁻¹)
        (fun t ht => (Real.hasDerivAt_log ht.ne').const_mul _)
        (fun t ht => by
          have h1 := (hasDerivAt_inv ht.ne').const_mul (-(cConst 2))
          have hval : -(cConst 2) * (-(t ^ 2)⁻¹) = cConst 2 * (t ^ 2)⁻¹ := by ring
          exact hval ▸ h1)]
    have hne : refQ x y + ε ^ 2 ≠ 0 := hs_pos.ne'
    push_cast; field_simp; ring
  · have hfun : (fun z : Point d => refHEps d ε x z) =
        fun z => cConst d * (refQ x z + ε ^ 2) ^ ((2 - (d : ℝ)) / 2) := by
      ext z; simp [refHEps, h2]
    rw [show refHEps d ε x = fun z => cConst d * (refQ x z + ε ^ 2) ^ ((2 - (d : ℝ)) / 2) from hfun,
      if_neg h2,
      lap_refQ_comp (ε := ε) hx hy32
        (h := fun t => cConst d * t ^ ((2 - (d : ℝ)) / 2))
        (h' := fun t => cConst d * ((2 - (d : ℝ)) / 2) * t ^ (-(d : ℝ) / 2))
        (h'' := fun t => cConst d * ((d : ℝ) * ((d : ℝ) - 2) / 4) * t ^ (-((d : ℝ) + 2) / 2))
        (fun t ht => by
          have h1 := (Real.hasDerivAt_rpow_const (p := (2 - (d : ℝ)) / 2) (Or.inl ht.ne')).const_mul (cConst d)
          have hval : cConst d * ((2 - (d : ℝ)) / 2 * t ^ ((2 - (d : ℝ)) / 2 - 1)) =
              cConst d * ((2 - (d : ℝ)) / 2) * t ^ (-(d : ℝ) / 2) := by
            have hexp : (2 - (d : ℝ)) / 2 - 1 = -(d : ℝ) / 2 := by ring
            rw [hexp]; ring
          exact hval ▸ h1)
        (fun t ht => by
          have h1 := (Real.hasDerivAt_rpow_const (p := -(d : ℝ) / 2) (Or.inl ht.ne')).const_mul
            (cConst d * ((2 - (d : ℝ)) / 2))
          have hval : cConst d * ((2 - (d : ℝ)) / 2) * (-(d : ℝ) / 2 * t ^ (-(d : ℝ) / 2 - 1)) =
              cConst d * ((d : ℝ) * ((d : ℝ) - 2) / 4) * t ^ (-((d : ℝ) + 2) / 2) := by
            have hexp : -(d : ℝ) / 2 - 1 = -((d : ℝ) + 2) / 2 := by ring
            rw [hexp]; ring
          exact hval ▸ h1)]
    have hpow_s : (refQ x y + ε ^ 2) ^ (-(d : ℝ) / 2) =
        (refQ x y + ε ^ 2) ^ (-((d : ℝ) + 2) / 2) * (refQ x y + ε ^ 2) := by
      rw [← Real.rpow_add_one hs_pos.ne']; congr 1; ring
    rw [hpow_s]; ring

private lemma green_repr_u {d : ℕ} (hd : 2 ≤ d)
    {u f : Point d → ℝ} {g : Point d → Point d} (hsol : dirichletSolution u f g) :
    ∀ᵐ x ∂(volume.restrict (innerBall d)),
      u x = -(∫ y in unitBall d, greenSing d x y * f y) := by
  let μ1 : Measure (Point d) := volume.restrict (innerBall d)
  let μ2 : Measure (Point d) := volume.restrict (unitBall d)
  have hu_int : IntegrableOn u (unitBall d) volume := hsol.1.1
  have hf_int : IntegrableOn f (unitBall d) volume := hsol.2.1
  have hdom_prod : Integrable (fun p : Point d × Point d => greenDom d (p.1 - p.2) * |f p.2|) (μ1.prod μ2) :=
    integrable_prod_kernel_mul (measurable_greenDom d) (greenDom_nonneg hd) (integrableOn_greenDom hd) hf_int
  have hGs_prod_int : Integrable (fun p : Point d × Point d => greenSing d p.1 p.2 * f p.2) (μ1.prod μ2) := by
    refine hdom_prod.mono' ((measurable_greenSing d).aestronglyMeasurable.mul hf_int.aestronglyMeasurable.comp_snd) ?_
    filter_upwards [ae_ne_prod_inner_unit (by omega),
      Measure.ae_prod_iff_ae_ae (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet) |>.mpr
        (ae_restrict_of_forall_mem (measurableSet_innerBall d) fun x hx =>
          ae_restrict_of_forall_mem (measurableSet_unitBall d) fun y hy => ⟨hx, hy⟩)] with p hne hp
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_greenSing_le_greenDom hd hp.1 hp.2 hne) (abs_nonneg _)
  have hint_pot : IntegrableOn (fun x => ∫ y in unitBall d, greenSing d x y * f y) (innerBall d) volume :=
    hGs_prod_int.integral_prod_left
  have hint_sum : IntegrableOn (fun x => u x + ∫ y in unitBall d, greenSing d x y * f y) (innerBall d) volume :=
    (hu_int.mono_set (ball_subset_ball (by norm_num))).add hint_pot
  have hae0 : ∀ᵐ x ∂(volume.restrict (innerBall d)),
      u x + ∫ y in unitBall d, greenSing d x y * f y = 0 := by
    refine ae_eq_zero_of_forall_test_mul_eq_zero isOpen_ball hint_sum fun ψ hψ_cd hψ_comp hψ_sub => ?_
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Point d) 1).exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
    set Mψ : ℝ := max M0 0
    have hMψ_nn : 0 ≤ Mψ := le_max_right _ _
    have hψ_bdd : ∀ x : Point d, |ψ x| ≤ Mψ := fun x => by
      by_cases hx : x ∈ closedBall (0 : Point d) 1
      · exact (hM0 x hx).trans (le_max_left _ _)
      · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          hx (ball_subset_closedBall (ball_subset_ball (by norm_num) (hψ_sub h)))
        rw [h0, abs_zero]; exact hMψ_nn
    -- For every `ε ∈ Ioo 0 1`, LHS(ε) = RHS(ε)
    let LHS : ℝ → ℝ := fun ε =>
      ∫ x in innerBall d, ψ x * ∫ y in unitBall d, lap (greenEps d ε x) y * u y
    let RHS : ℝ → ℝ := fun ε =>
      ∫ x in innerBall d, ψ x * ∫ y in unitBall d, f y * greenEps d ε x y
    have hEq_ev : LHS =ᶠ[𝓝[>] 0] RHS := by
      filter_upwards [self_mem_nhdsWithin] with ε hε
      dsimp [LHS, RHS]
      refine setIntegral_congr_fun (measurableSet_innerBall d) fun x hx => ?_
      rw [dirichletSolution_greenEps_eq hd hsol hx hε]
    -- Limit of RHS(ε) as ε → 0⁺ via DCT on μ1.prod μ2
    have hRHS_lim : Tendsto RHS (𝓝[>] 0)
        (𝓝 (∫ x in innerBall d, ψ x * ∫ y in unitBall d, greenSing d x y * f y)) := by
      have hRHS_prod : ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
          RHS ε = ∫ p : Point d × Point d, ψ p.1 * (f p.2 * greenEps d ε p.1 p.2) ∂(μ1.prod μ2) := fun ε hε hε1 => by
        dsimp [RHS]
        have hGe_meas : Measurable (fun p : Point d × Point d => greenEps d ε p.1 p.2) := by
          have h1 : Continuous (fun p : Point d × Point d => phiEps d ε (p.1 - p.2)) :=
            (contDiff_phiEps hε).continuous.comp (continuous_fst.sub continuous_snd)
          have hQ : Measurable (fun p : Point d × Point d => refQ p.1 p.2 + ε ^ 2) :=
            (contDiffOn_refQ_prod.continuous.measurable).add measurable_const
          have h2 : Measurable (fun p : Point d × Point d => refHEps d ε p.1 p.2) := by
            unfold refHEps; split_ifs
            · exact measurable_const.mul (Real.measurable_log.comp hQ)
            · exact measurable_const.mul (hQ.pow_const _)
          exact h1.measurable.sub h2
        have hint_p : Integrable (fun p : Point d × Point d => ψ p.1 * (f p.2 * greenEps d ε p.1 p.2)) (μ1.prod μ2) := by
          refine (hdom_prod.const_mul Mψ).mono'
            ((hψ_cd.continuous.aestronglyMeasurable.comp_fst).mul
              (hf_int.aestronglyMeasurable.comp_snd.mul hGe_meas.aestronglyMeasurable)) ?_
          filter_upwards [ae_ne_prod_inner_unit (by omega),
            Measure.ae_prod_iff_ae_ae (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet) |>.mpr
              (ae_restrict_of_forall_mem (measurableSet_innerBall d) fun x hx =>
                ae_restrict_of_forall_mem (measurableSet_unitBall d) fun y hy => ⟨hx, hy⟩)] with p hne hp
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          calc |ψ p.1| * (|f p.2| * |greenEps d ε p.1 p.2|)
              ≤ Mψ * (|f p.2| * greenDom d (p.1 - p.2)) :=
                mul_le_mul (hψ_bdd p.1)
                  (mul_le_mul_of_nonneg_left (abs_greenEps_le_greenDom hd hε.le hε1 hp.1 hp.2 hne) (abs_nonneg _))
                  (by positivity) hMψ_nn
            _ = Mψ * (greenDom d (p.1 - p.2) * |f p.2|) := by ring
        rw [integral_prod _ hint_p]
        refine setIntegral_congr_fun (measurableSet_innerBall d) fun x _ => ?_
        dsimp only [μ2]
        rw [integral_const_mul]
      have hlim_prod : (∫ x in innerBall d, ψ x * ∫ y in unitBall d, greenSing d x y * f y) =
          ∫ p : Point d × Point d, ψ p.1 * (f p.2 * greenSing d p.1 p.2) ∂(μ1.prod μ2) := by
        have hint_s : Integrable (fun p : Point d × Point d => ψ p.1 * (f p.2 * greenSing d p.1 p.2)) (μ1.prod μ2) := by
          refine (hdom_prod.const_mul Mψ).mono'
            ((hψ_cd.continuous.aestronglyMeasurable.comp_fst).mul
              (hf_int.aestronglyMeasurable.comp_snd.mul (measurable_greenSing d).aestronglyMeasurable)) ?_
          filter_upwards [ae_ne_prod_inner_unit (by omega),
            Measure.ae_prod_iff_ae_ae (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet) |>.mpr
              (ae_restrict_of_forall_mem (measurableSet_innerBall d) fun x hx =>
                ae_restrict_of_forall_mem (measurableSet_unitBall d) fun y hy => ⟨hx, hy⟩)] with p hne hp
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          calc |ψ p.1| * (|f p.2| * |greenSing d p.1 p.2|)
              ≤ Mψ * (|f p.2| * greenDom d (p.1 - p.2)) :=
                mul_le_mul (hψ_bdd p.1)
                  (mul_le_mul_of_nonneg_left (abs_greenSing_le_greenDom hd hp.1 hp.2 hne) (abs_nonneg _))
                  (by positivity) hMψ_nn
            _ = Mψ * (greenDom d (p.1 - p.2) * |f p.2|) := by ring
        rw [integral_prod _ hint_s]
        refine setIntegral_congr_fun (measurableSet_innerBall d) fun x _ => ?_
        dsimp only [μ2]
        rw [integral_const_mul]
        congr 1
        refine setIntegral_congr_fun (measurableSet_unitBall d) fun y _ => mul_comm _ _
      rw [hlim_prod]
      have hev_eq : RHS =ᶠ[𝓝[>] 0]
          fun ε => ∫ p : Point d × Point d, ψ p.1 * (f p.2 * greenEps d ε p.1 p.2) ∂(μ1.prod μ2) := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
        exact hRHS_prod ε hε.1 hε.2.le
      rw [tendsto_congr' hev_eq]
      refine tendsto_integral_filter_of_dominated_convergence
        (fun p => Mψ * (greenDom d (p.1 - p.2) * |f p.2|)) ?_ ?_ (hdom_prod.const_mul Mψ) ?_
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
        have hGe_meas : Measurable (fun p : Point d × Point d => greenEps d ε p.1 p.2) := by
          have h1 : Continuous (fun p : Point d × Point d => phiEps d ε (p.1 - p.2)) :=
            (contDiff_phiEps hε.1).continuous.comp (continuous_fst.sub continuous_snd)
          have hQ : Measurable (fun p : Point d × Point d => refQ p.1 p.2 + ε ^ 2) :=
            (contDiffOn_refQ_prod.continuous.measurable).add measurable_const
          have h2 : Measurable (fun p : Point d × Point d => refHEps d ε p.1 p.2) := by
            unfold refHEps; split_ifs
            · exact measurable_const.mul (Real.measurable_log.comp hQ)
            · exact measurable_const.mul (hQ.pow_const _)
          exact h1.measurable.sub h2
        exact (hψ_cd.continuous.aestronglyMeasurable.comp_fst).mul
          (hf_int.aestronglyMeasurable.comp_snd.mul hGe_meas.aestronglyMeasurable)
      · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
        filter_upwards [ae_ne_prod_inner_unit (by omega),
          Measure.ae_prod_iff_ae_ae (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet) |>.mpr
            (ae_restrict_of_forall_mem (measurableSet_innerBall d) fun x hx =>
              ae_restrict_of_forall_mem (measurableSet_unitBall d) fun y hy => ⟨hx, hy⟩)] with p hne hp
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        calc |ψ p.1| * (|f p.2| * |greenEps d ε p.1 p.2|)
            ≤ Mψ * (|f p.2| * greenDom d (p.1 - p.2)) :=
              mul_le_mul (hψ_bdd p.1)
                (mul_le_mul_of_nonneg_left (abs_greenEps_le_greenDom hd hε.1.le hε.2.le hp.1 hp.2 hne) (abs_nonneg _))
                (by positivity) hMψ_nn
          _ = Mψ * (greenDom d (p.1 - p.2) * |f p.2|) := by ring
      · filter_upwards [ae_ne_prod_inner_unit (by omega),
          Measure.ae_prod_iff_ae_ae (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet) |>.mpr
            (ae_restrict_of_forall_mem (measurableSet_innerBall d) fun x hx =>
              ae_restrict_of_forall_mem (measurableSet_unitBall d) fun y hy => ⟨hx, hy⟩)] with p hne hp
        exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_greenEps hp.1 hp.2 hne))
    -- Limit of LHS(ε) as ε → 0⁺ via Fubini + approx_identity_phiEps + lap_refHEps_bound
    have hLHS_lim : Tendsto LHS (𝓝[>] 0) (𝓝 (-(∫ x in innerBall d, u x * ψ x))) := by
      set Cref : ℝ := if d = 2 then 16 * cConst 2
        else (d : ℝ) * ((d : ℝ) - 2) * cConst d * (4 : ℝ) ^ (((d : ℝ) + 2) / 2)
      have hCref_nn : 0 ≤ Cref := by
        dsimp [Cref]; split_ifs
        · have := cConst_pos (show 2 ≤ 2 by norm_num); positivity
        · have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 3 ≤ d by omega)
          have := cConst_pos hd; exact mul_nonneg (mul_nonneg (by nlinarith) this.le) (by positivity)
      let T1 : ℝ → ℝ := fun ε =>
        ∫ y in unitBall d, u y * ∫ x in innerBall d, lap (phiEps d ε) (x - y) * ψ x
      let T2 : ℝ → ℝ := fun ε =>
        ∫ y in unitBall d, u y * ∫ x in innerBall d, lap (refHEps d ε x) y * ψ x
      have hLHS_split : ∀ ε : ℝ, 0 < ε → LHS ε = T1 ε - T2 ε := fun ε hε => by
        dsimp [LHS, T1, T2]
        have hphi_lap_cont : Continuous (fun p : Point d × Point d => lap (phiEps d ε) (p.1 - p.2)) := by
          have heq : (fun p : Point d × Point d => lap (phiEps d ε) (p.1 - p.2)) =
              fun p => -(cConst d * ε ^ (-(d : ℝ)) * rho d (ε⁻¹ • (p.1 - p.2))) :=
            funext fun p => lap_phiEps hd hε (p.1 - p.2)
          rw [heq]
          exact (continuous_const.mul ((continuous_rho d).comp
            ((continuous_const_smul ε⁻¹).comp (continuous_fst.sub continuous_snd)))).neg
        have hP1_int : Integrable (fun p : Point d × Point d => ψ p.1 * (lap (phiEps d ε) (p.1 - p.2) * u p.2))
            (μ1.prod μ2) := by
          obtain ⟨M1, hM1⟩ := ((isCompact_closedBall (0 : Point d) 1).prod
            (isCompact_closedBall (0 : Point d) 1)).exists_bound_of_continuousOn hphi_lap_cont.continuousOn
          have hdom : Integrable (fun p : Point d × Point d => (Mψ * max M1 0) * ‖u p.2‖) (μ1.prod μ2) := by
            have h1 : Integrable (fun _ : Point d => (1 : ℝ)) μ1 := integrableOn_const measure_ball_lt_top.ne
            simpa using (h1.mul_prod (hu_int.norm.const_mul (Mψ * max M1 0)))
          refine hdom.mono'
            ((hψ_cd.continuous.aestronglyMeasurable.comp_fst).mul
              (hphi_lap_cont.aestronglyMeasurable.mul hu_int.aestronglyMeasurable.comp_snd)) ?_
          filter_upwards [Measure.ae_prod_iff_ae_ae (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet) |>.mpr
            (ae_restrict_of_forall_mem (measurableSet_innerBall d) fun x hx =>
              ae_restrict_of_forall_mem (measurableSet_unitBall d) fun y hy => ⟨hx, hy⟩)] with p hp
          rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
          have hp_cl : p ∈ closedBall (0 : Point d) 1 ×ˢ closedBall (0 : Point d) 1 :=
            ⟨ball_subset_closedBall (ball_subset_ball (by norm_num) hp.1), ball_subset_closedBall hp.2⟩
          calc |ψ p.1| * (|lap (phiEps d ε) (p.1 - p.2)| * |u p.2|)
              ≤ Mψ * (max M1 0 * |u p.2|) :=
                mul_le_mul (hψ_bdd p.1)
                  (mul_le_mul_of_nonneg_right ((hM1 p hp_cl).trans (le_max_left _ _)) (abs_nonneg _))
                  (by positivity) hMψ_nn
            _ = Mψ * max M1 0 * |u p.2| := by ring
        have hRef_meas : AEStronglyMeasurable (fun p : Point d × Point d => lap (refHEps d ε p.1) p.2)
            (μ1.prod μ2) := by
          have hm_rhs : Measurable (fun p : Point d × Point d =>
              if d = 2 then -(4 * cConst 2 * ‖p.1‖ ^ 2 * ((refQ p.1 p.2 + ε ^ 2) ^ 2)⁻¹ * ε ^ 2)
              else -((d : ℝ) * ((d : ℝ) - 2) * cConst d * ‖p.1‖ ^ 2 *
                (refQ p.1 p.2 + ε ^ 2) ^ (-((d : ℝ) + 2) / 2) * ε ^ 2)) := by
            have hQ : Measurable (fun p : Point d × Point d => refQ p.1 p.2 + ε ^ 2) :=
              contDiffOn_refQ_prod.continuous.measurable.add measurable_const
            have hnx : Measurable (fun p : Point d × Point d => ‖p.1‖ ^ 2) :=
              ((continuous_norm.comp continuous_fst).pow 2).measurable
            split_ifs
            · exact (((measurable_const.mul hnx).mul (hQ.pow_const 2).inv).mul measurable_const).neg
            · exact (((measurable_const.mul hnx).mul (hQ.pow_const _)).mul measurable_const).neg
          exact hm_rhs.aestronglyMeasurable.congr (by
            filter_upwards [Measure.ae_prod_iff_ae_ae (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet) |>.mpr
              (ae_restrict_of_forall_mem (measurableSet_innerBall d) fun x hx =>
                ae_restrict_of_forall_mem (measurableSet_unitBall d) fun y hy => ⟨hx, hy⟩)] with p hp
            exact (lap_refHEps_formula hp.1 hp.2).symm)
        have hP2_int : Integrable (fun p : Point d × Point d => ψ p.1 * (lap (refHEps d ε p.1) p.2 * u p.2))
            (μ1.prod μ2) := by
          have hdom : Integrable (fun p : Point d × Point d => (Mψ * (Cref * ε ^ 2)) * ‖u p.2‖) (μ1.prod μ2) := by
            have h1 : Integrable (fun _ : Point d => (1 : ℝ)) μ1 := integrableOn_const measure_ball_lt_top.ne
            simpa using (h1.mul_prod (hu_int.norm.const_mul (Mψ * (Cref * ε ^ 2))))
          refine hdom.mono'
            ((hψ_cd.continuous.aestronglyMeasurable.comp_fst).mul
              (hRef_meas.mul hu_int.aestronglyMeasurable.comp_snd)) ?_
          filter_upwards [Measure.ae_prod_iff_ae_ae (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet) |>.mpr
            (ae_restrict_of_forall_mem (measurableSet_innerBall d) fun x hx =>
              ae_restrict_of_forall_mem (measurableSet_unitBall d) fun y hy => ⟨hx, hy⟩)] with p hp
          rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
          calc |ψ p.1| * (|lap (refHEps d ε p.1) p.2| * |u p.2|)
              ≤ Mψ * (Cref * ε ^ 2 * |u p.2|) :=
                mul_le_mul (hψ_bdd p.1)
                  (mul_le_mul_of_nonneg_right (lap_refHEps_bound hd hp.1 hp.2) (abs_nonneg _))
                  (by positivity) hMψ_nn
            _ = Mψ * (Cref * ε ^ 2) * |u p.2| := by ring
        have hI1 : (∫ p : Point d × Point d, ψ p.1 * (lap (phiEps d ε) (p.1 - p.2) * u p.2) ∂(μ1.prod μ2)) =
            ∫ y in unitBall d, u y * ∫ x in innerBall d, lap (phiEps d ε) (x - y) * ψ x := by
          rw [integral_prod_symm _ hP1_int]
          refine setIntegral_congr_fun (measurableSet_unitBall d) fun y _ => ?_
          rw [← integral_const_mul]
          refine setIntegral_congr_fun (measurableSet_innerBall d) fun x _ => by ring
        have hI2 : (∫ p : Point d × Point d, ψ p.1 * (lap (refHEps d ε p.1) p.2 * u p.2) ∂(μ1.prod μ2)) =
            ∫ y in unitBall d, u y * ∫ x in innerBall d, lap (refHEps d ε x) y * ψ x := by
          rw [integral_prod_symm _ hP2_int]
          refine setIntegral_congr_fun (measurableSet_unitBall d) fun y _ => ?_
          rw [← integral_const_mul]
          refine setIntegral_congr_fun (measurableSet_innerBall d) fun x _ => by ring
        have hP_sub : Integrable (fun p : Point d × Point d =>
            ψ p.1 * (lap (phiEps d ε) (p.1 - p.2) * u p.2) -
              ψ p.1 * (lap (refHEps d ε p.1) p.2 * u p.2)) (μ1.prod μ2) := hP1_int.sub hP2_int
        rw [← hI1, ← hI2, ← integral_sub hP1_int hP2_int, integral_prod _ hP_sub]
        refine setIntegral_congr_fun (measurableSet_innerBall d) fun x hx => ?_
        dsimp only [μ2]
        rw [← integral_const_mul]
        refine setIntegral_congr_fun (measurableSet_unitBall d) fun y hy => ?_
        have hphi2 : ContDiffOn ℝ 2 (fun z : Point d => phiEps d ε (x - z)) (unitBall d) :=
          (((contDiff_phiEps hε).comp (contDiff_const.sub contDiff_id)).of_le
            (WithTop.coe_le_coe.mpr le_top)).contDiffOn
        have href2 : ContDiffOn ℝ 2 (refHEps d ε x) (unitBall d) :=
          ((contDiffOn_refHEps_right (ε := ε) hx).of_le (WithTop.coe_le_coe.mpr le_top)).mono
            (ball_subset_ball (by norm_num))
        have hlap_eq : lap (greenEps d ε x) y = lap (phiEps d ε) (x - y) - lap (refHEps d ε x) y := by
          change lap (fun z => phiEps d ε (x - z) - refHEps d ε x z) y = _
          rw [lap_sub_on_open isOpen_ball hphi2 href2 hy,
            lap_sub_left_eq ((contDiff_phiEps hε).of_le (WithTop.coe_le_coe.mpr le_top)) x y]
        rw [hlap_eq]; ring
      -- Limit of T1(ε) as ε → 0⁺ via approx_identity_phiEps + DCT
      have hT1_lim : Tendsto T1 (𝓝[>] 0) (𝓝 (-(∫ x in innerBall d, u x * ψ x))) := by
        obtain ⟨happrox_lim, M1, hM1_nn, happrox_bdd⟩ :=
          approx_identity_phiEps hd hψ_cd.continuous hψ_sub ⟨Mψ, hMψ_nn, hψ_bdd⟩
        have hset_eq : (-(∫ x in innerBall d, u x * ψ x)) = ∫ y in unitBall d, u y * (-(ψ y)) := by
          rw [← integral_neg]
          have hts_in : tsupport (fun x => -(u x * ψ x)) ⊆ innerBall d := by
            have h1 : tsupport (fun x => -(u x * ψ x)) = tsupport (u * ψ) := tsupport_neg (u * ψ)
            rw [h1]; exact tsupport_mul_subset_right.trans hψ_sub
          have hts_unit : tsupport (fun x => -(u x * ψ x)) ⊆ unitBall d :=
            hts_in.trans (ball_subset_ball (by norm_num))
          have heq_in : (∫ x in innerBall d, -(u x * ψ x)) = ∫ x in unitBall d, -(u x * ψ x) := by
            rw [setIntegral_eq_integral_of_tsupport_subset hts_in,
              setIntegral_eq_integral_of_tsupport_subset hts_unit]
          rw [heq_in]
          refine setIntegral_congr_fun (measurableSet_unitBall d) fun y _ => by ring
        rw [hset_eq]
        refine tendsto_integral_filter_of_dominated_convergence (fun y => M1 * ‖u y‖) ?_ ?_
          (hu_int.norm.const_mul M1) ?_
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          have hphi_lap_cont : Continuous (Function.uncurry (fun y x : Point d => lap (phiEps d ε) (x - y) * ψ x)) := by
            have heq : Function.uncurry (fun y x : Point d => lap (phiEps d ε) (x - y) * ψ x) =
                fun p => -(cConst d * ε ^ (-(d : ℝ)) * rho d (ε⁻¹ • (p.2 - p.1))) * ψ p.2 :=
              funext fun p => by simp [Function.uncurry, lap_phiEps hd hε (p.2 - p.1)]
            rw [heq]
            exact ((continuous_const.mul ((continuous_rho d).comp
              ((continuous_const_smul ε⁻¹).comp (continuous_snd.sub continuous_fst)))).neg).mul
              (hψ_cd.continuous.comp continuous_snd)
          have hm_inner : StronglyMeasurable (fun y : Point d => ∫ x in innerBall d, lap (phiEps d ε) (x - y) * ψ x) :=
            hphi_lap_cont.stronglyMeasurable.integral_prod_right
          exact hu_int.aestronglyMeasurable.mul hm_inner.aestronglyMeasurable
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          refine ae_of_all _ fun y => ?_
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
          have hneg : |∫ x in innerBall d, lap (phiEps d ε) (x - y) * ψ x| =
              |∫ x in innerBall d, (-(lap (phiEps d ε) (x - y))) * ψ x| := by
            rw [← abs_neg, ← integral_neg]
            congr 1; refine setIntegral_congr_fun (measurableSet_innerBall d) fun x _ => by ring
          rw [hneg]
          calc |u y| * |∫ x in innerBall d, (-(lap (phiEps d ε) (x - y))) * ψ x|
              ≤ |u y| * M1 := mul_le_mul_of_nonneg_left (happrox_bdd ε hε y) (abs_nonneg _)
            _ = M1 * |u y| := mul_comm _ _
        · refine ae_of_all _ fun y => ?_
          have hneg_pt : ∀ ε : ℝ, (∫ x in innerBall d, lap (phiEps d ε) (x - y) * ψ x) =
              -(∫ x in innerBall d, (-(lap (phiEps d ε) (x - y))) * ψ x) := fun ε => by
            rw [← integral_neg]; refine setIntegral_congr_fun (measurableSet_innerBall d) fun x _ => by ring
          simp_rw [hneg_pt]
          exact tendsto_const_nhds.mul (happrox_lim y).neg
      -- Limit of T2(ε) as ε → 0⁺ is 0
      have hT2_lim : Tendsto T2 (𝓝[>] 0) (𝓝 0) := by
        have hT2_bd : ∀ ε : ℝ, 0 < ε → |T2 ε| ≤
            (Cref * Mψ * (volume : Measure (Point d)).real (innerBall d) * ∫ y in unitBall d, |u y|) * ε ^ 2 := by
          intro ε hε
          dsimp [T2]
          have hinner_bd : ∀ y ∈ unitBall d,
              |∫ x in innerBall d, lap (refHEps d ε x) y * ψ x| ≤
                Cref * Mψ * (volume : Measure (Point d)).real (innerBall d) * ε ^ 2 := fun y hy => by
            calc |∫ x in innerBall d, lap (refHEps d ε x) y * ψ x|
                ≤ ∫ x in innerBall d, |lap (refHEps d ε x) y * ψ x| := abs_integral_le_integral_abs
              _ ≤ ∫ _ in innerBall d, (Cref * ε ^ 2 * Mψ) := by
                  have hmeas_x : AEStronglyMeasurable (fun x => |lap (refHEps d ε x) y * ψ x|)
                      (volume.restrict (innerBall d)) := by
                    have hm : Measurable (fun x : Point d =>
                        |((if d = 2 then -(4 * cConst 2 * ‖x‖ ^ 2 * ((refQ x y + ε ^ 2) ^ 2)⁻¹ * ε ^ 2)
                          else -((d : ℝ) * ((d : ℝ) - 2) * cConst d * ‖x‖ ^ 2 *
                            (refQ x y + ε ^ 2) ^ (-((d : ℝ) + 2) / 2) * ε ^ 2)) * ψ x)|) := by
                      have hQ : Measurable (fun x : Point d => refQ x y + ε ^ 2) :=
                        (contDiffOn_refQ_prod.continuous.comp (continuous_id.prodMk continuous_const)).measurable.add
                          measurable_const
                      have hnx : Measurable (fun x : Point d => ‖x‖ ^ 2) := (continuous_norm.pow 2).measurable
                      split_ifs
                      · exact ((((measurable_const.mul hnx).mul (hQ.pow_const 2).inv).mul measurable_const).neg.mul
                          hψ_cd.continuous.measurable).norm
                      · exact ((((measurable_const.mul hnx).mul (hQ.pow_const _)).mul measurable_const).neg.mul
                          hψ_cd.continuous.measurable).norm
                    exact hm.aestronglyMeasurable.congr ((ae_restrict_iff' (measurableSet_innerBall d)).mpr
                      (ae_of_all _ fun x hx => by dsimp only; rw [lap_refHEps_formula hx hy]))
                  have hint_lhs : IntegrableOn (fun x => |lap (refHEps d ε x) y * ψ x|) (innerBall d) volume := by
                    have hconst : IntegrableOn (fun _ : Point d => Cref * ε ^ 2 * Mψ) (innerBall d) volume :=
                      integrableOn_const measure_ball_lt_top.ne
                    refine hconst.mono' hmeas_x
                      ((ae_restrict_iff' (measurableSet_innerBall d)).mpr (ae_of_all _ fun x hx => ?_))
                    rw [Real.norm_eq_abs, abs_abs, abs_mul]
                    exact mul_le_mul (lap_refHEps_bound hd hx hy) (hψ_bdd x) (abs_nonneg _)
                      (mul_nonneg hCref_nn (sq_nonneg ε))
                  refine setIntegral_mono_on hint_lhs (integrableOn_const measure_ball_lt_top.ne)
                    (measurableSet_innerBall d) fun x hx => ?_
                  rw [abs_mul]
                  exact mul_le_mul (lap_refHEps_bound hd hx hy) (hψ_bdd x) (abs_nonneg _)
                    (mul_nonneg hCref_nn (sq_nonneg ε))
              _ = Cref * Mψ * (volume : Measure (Point d)).real (innerBall d) * ε ^ 2 := by
                  rw [setIntegral_const, smul_eq_mul]; ring
          have hm_inner : AEStronglyMeasurable
              (fun y : Point d => ∫ x in innerBall d, lap (refHEps d ε x) y * ψ x)
              (volume.restrict (unitBall d)) := by
            have hm_rhs : Measurable (Function.uncurry (fun y x : Point d =>
                (if d = 2 then -(4 * cConst 2 * ‖x‖ ^ 2 * ((refQ x y + ε ^ 2) ^ 2)⁻¹ * ε ^ 2)
                 else -((d : ℝ) * ((d : ℝ) - 2) * cConst d * ‖x‖ ^ 2 *
                   (refQ x y + ε ^ 2) ^ (-((d : ℝ) + 2) / 2) * ε ^ 2)) * ψ x)) := by
              have hQ : Measurable (fun p : Point d × Point d => refQ p.2 p.1 + ε ^ 2) :=
                (contDiffOn_refQ_prod.continuous.comp (continuous_snd.prodMk continuous_fst)).measurable.add
                  measurable_const
              have hnx : Measurable (fun p : Point d × Point d => ‖p.2‖ ^ 2) :=
                ((continuous_norm.comp continuous_snd).pow 2).measurable
              change Measurable (fun p : Point d × Point d =>
                (if d = 2 then -(4 * cConst 2 * ‖p.2‖ ^ 2 * ((refQ p.2 p.1 + ε ^ 2) ^ 2)⁻¹ * ε ^ 2)
                 else -((d : ℝ) * ((d : ℝ) - 2) * cConst d * ‖p.2‖ ^ 2 *
                   (refQ p.2 p.1 + ε ^ 2) ^ (-((d : ℝ) + 2) / 2) * ε ^ 2)) * ψ p.2)
              split_ifs
              · exact ((((measurable_const.mul hnx).mul (hQ.pow_const 2).inv).mul measurable_const).neg).mul
                  (hψ_cd.continuous.comp continuous_snd).measurable
              · exact ((((measurable_const.mul hnx).mul (hQ.pow_const _)).mul measurable_const).neg).mul
                  (hψ_cd.continuous.comp continuous_snd).measurable
            refine (hm_rhs.stronglyMeasurable.integral_prod_right (ν := volume.restrict (innerBall d))).aestronglyMeasurable.congr ?_
            refine (ae_restrict_iff' (measurableSet_unitBall d)).mpr (ae_of_all _ fun y hy => ?_)
            refine setIntegral_congr_fun (measurableSet_innerBall d) fun x hx => ?_
            rw [lap_refHEps_formula hx hy]
          have hint_T2 : IntegrableOn
              (fun y => |u y * ∫ x in innerBall d, lap (refHEps d ε x) y * ψ x|) (unitBall d) volume := by
            refine (hu_int.abs.const_mul (Cref * Mψ * (volume : Measure (Point d)).real (innerBall d) * ε ^ 2)).mono'
              (hu_int.aestronglyMeasurable.mul hm_inner).norm
              ((ae_restrict_iff' (measurableSet_unitBall d)).mpr (ae_of_all _ fun y hy => ?_))
            rw [Real.norm_eq_abs, abs_abs, abs_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (hinner_bd y hy) (abs_nonneg _)
          calc |∫ y in unitBall d, u y * ∫ x in innerBall d, lap (refHEps d ε x) y * ψ x|
              ≤ ∫ y in unitBall d, |u y * ∫ x in innerBall d, lap (refHEps d ε x) y * ψ x| :=
                abs_integral_le_integral_abs
            _ ≤ ∫ y in unitBall d, (Cref * Mψ * (volume : Measure (Point d)).real (innerBall d) * ε ^ 2) * |u y| := by
                refine setIntegral_mono_on hint_T2 (hu_int.abs.const_mul _) (measurableSet_unitBall d) fun y hy => ?_
                rw [abs_mul, mul_comm]
                exact mul_le_mul_of_nonneg_right (hinner_bd y hy) (abs_nonneg _)
            _ = (Cref * Mψ * (volume : Measure (Point d)).real (innerBall d) * ∫ y in unitBall d, |u y|) * ε ^ 2 := by
                rw [integral_const_mul]; ring
        have hsq0 : Tendsto (fun ε : ℝ =>
            (Cref * Mψ * (volume : Measure (Point d)).real (innerBall d) * ∫ y in unitBall d, |u y|) * ε ^ 2)
            (𝓝[>] 0) (𝓝 0) := by
          have h := ((continuous_pow 2 : Continuous (fun ε : ℝ => ε ^ 2)).tendsto (0 : ℝ))
          simpa using tendsto_const_nhds.mul (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) h)
        exact squeeze_zero_norm'
          (Filter.mem_of_superset self_mem_nhdsWithin fun ε hε => by
            show ‖T2 ε‖ ≤ _; rw [Real.norm_eq_abs]; exact hT2_bd ε hε) hsq0
      have hev_split : LHS =ᶠ[𝓝[>] 0] fun ε => T1 ε - T2 ε :=
        Filter.mem_of_superset self_mem_nhdsWithin fun ε hε => hLHS_split ε hε
      rw [tendsto_congr' hev_split]
      simpa using hT1_lim.sub hT2_lim
    have heq_lim : -(∫ x in innerBall d, u x * ψ x) =
        ∫ x in innerBall d, ψ x * ∫ y in unitBall d, greenSing d x y * f y :=
      tendsto_nhds_unique (hLHS_lim.congr' hEq_ev) hRHS_lim
    have hint1 : IntegrableOn (fun x => u x * ψ x) (innerBall d) volume := by
      refine ((hu_int.mono_set (ball_subset_ball (by norm_num))).norm.const_mul Mψ).mono'
        ((hu_int.mono_set (ball_subset_ball (by norm_num))).aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hψ_bdd x) (abs_nonneg _)
    have hint2 : IntegrableOn (fun x => (∫ y in unitBall d, greenSing d x y * f y) * ψ x) (innerBall d) volume := by
      refine (hint_pot.norm.const_mul Mψ).mono'
        (hint_pot.aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable)
        (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hψ_bdd x) (abs_nonneg _)
    have hcomm : (∫ x in innerBall d, (∫ y in unitBall d, greenSing d x y * f y) * ψ x) =
        ∫ x in innerBall d, ψ x * ∫ y in unitBall d, greenSing d x y * f y :=
      setIntegral_congr_fun (measurableSet_innerBall d) fun _ _ => mul_comm _ _
    calc (∫ x in innerBall d, (u x + ∫ y in unitBall d, greenSing d x y * f y) * ψ x)
        = (∫ x in innerBall d, (u x * ψ x + (∫ y in unitBall d, greenSing d x y * f y) * ψ x)) :=
          setIntegral_congr_fun (measurableSet_innerBall d) fun _ _ => by ring
      _ = (∫ x in innerBall d, u x * ψ x) +
            ∫ x in innerBall d, (∫ y in unitBall d, greenSing d x y * f y) * ψ x :=
          integral_add hint1 hint2
      _ = 0 := by rw [hcomm]; linarith
  filter_upwards [hae0] with x hx
  linarith

private lemma green_repr_g {d : ℕ} (hd : 2 ≤ d)
    {u f : Point d → ℝ} {g : Point d → Point d} (hsol : dirichletSolution u f g) (i : Fin d) :
    ∀ᵐ x ∂(volume.restrict (innerBall d)),
      g x i = -(∫ y in unitBall d, gradXGreenSing d x y i * f y) := by
  let μ1 : Measure (Point d) := volume.restrict (innerBall d)
  let μ2 : Measure (Point d) := volume.restrict (unitBall d)
  rcases hsol with ⟨⟨hu_int, hg_int, v, hv_test, hv_lim⟩, hf_int, hweak⟩
  have hsol' : dirichletSolution u f g := ⟨⟨hu_int, hg_int, v, hv_test, hv_lim⟩, hf_int, hweak⟩
  have hu_repr := green_repr_u hd hsol'
  have hdom_g : Integrable (fun p : Point d × Point d =>
      (gradDomConst d * ‖p.1 - p.2‖ ^ (1 - (d : ℝ))) * |f p.2|) (μ1.prod μ2) := by
    have hK_int : IntegrableOn (fun z : Point d => gradDomConst d * ‖z‖ ^ (1 - (d : ℝ)))
        (ball (0 : Point d) 2) volume :=
      (integrableOn_norm_rpow_ball (d := d) (α := 1) (R := 2) (by omega) zero_lt_one (by norm_num)).const_mul _
    exact integrable_prod_kernel_mul
      (measurable_const.mul (continuous_norm.measurable.pow_const _))
      (fun z => mul_nonneg (gradDomConst_pos hd).le (Real.rpow_nonneg (norm_nonneg z) _))
      hK_int hf_int
  have hdom_u : Integrable (fun p : Point d × Point d => greenDom d (p.1 - p.2) * |f p.2|) (μ1.prod μ2) :=
    integrable_prod_kernel_mul (measurable_greenDom d) (greenDom_nonneg hd) (integrableOn_greenDom hd) hf_int
  have hGrad_prod_int : Integrable (fun p : Point d × Point d => gradXGreenSing d p.1 p.2 i * f p.2) (μ1.prod μ2) := by
    refine hdom_g.mono' ((measurable_gradXGreenSing d i).aestronglyMeasurable.mul hf_int.aestronglyMeasurable.comp_snd) ?_
    filter_upwards [ae_ne_prod_inner_unit (by omega),
      Measure.ae_prod_iff_ae_ae (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet) |>.mpr
        (ae_restrict_of_forall_mem (measurableSet_innerBall d) fun x hx =>
          ae_restrict_of_forall_mem (measurableSet_unitBall d) fun y hy => ⟨hx, hy⟩)] with p hne hp
    rw [Real.norm_eq_abs, abs_mul]
    have hcoord : |gradXGreenSing d p.1 p.2 i| ≤ gradDomConst d * ‖p.1 - p.2‖ ^ (1 - (d : ℝ)) := by
      refine le_of_tendsto (tendsto_partialDeriv_x_greenEps i hp.1 hp.2 hne).abs ?_
      filter_upwards [self_mem_nhdsWithin] with ε hε
      exact abs_partialDeriv_x_greenEps_le hd hε i hp.1 hp.2 hne
    exact mul_le_mul_of_nonneg_right hcoord (abs_nonneg _)
  have hint_gpot : IntegrableOn (fun x => ∫ y in unitBall d, gradXGreenSing d x y i * f y) (innerBall d) volume :=
    hGrad_prod_int.integral_prod_left
  let proj : Point d →L[ℝ] ℝ := EuclideanSpace.proj i
  have hgi_int : IntegrableOn (fun x => g x i) (innerBall d) volume :=
    IntegrableOn.mono_set (proj.integrable_comp hg_int) (ball_subset_ball (by norm_num))
  have hint_sum : IntegrableOn (fun x => g x i + ∫ y in unitBall d, gradXGreenSing d x y i * f y)
      (innerBall d) volume := hgi_int.add hint_gpot
  have hae0 : ∀ᵐ x ∂(volume.restrict (innerBall d)),
      g x i + ∫ y in unitBall d, gradXGreenSing d x y i * f y = 0 := by
    refine ae_eq_zero_of_forall_test_mul_eq_zero isOpen_ball hint_sum fun ψ hψ_cd hψ_comp hψ_sub => ?_
    have hψ1 : ContDiff ℝ 1 ψ := hψ_cd.of_le (WithTop.coe_le_coe.mpr le_top)
    have hpψ_cont : Continuous (partialDeriv i ψ) := (contDiff_partialDeriv (n := 0) i hψ1).continuous
    have hpψ_sub : tsupport (partialDeriv i ψ) ⊆ innerBall d :=
      (tsupport_partialDeriv_subset i ψ).trans hψ_sub
    obtain ⟨M0, hM0⟩ := (isCompact_closedBall (0 : Point d) 1).exists_bound_of_continuousOn hψ_cd.continuous.continuousOn
    obtain ⟨M1, hM1⟩ := (isCompact_closedBall (0 : Point d) 1).exists_bound_of_continuousOn hpψ_cont.continuousOn
    set Mψ : ℝ := max M0 0
    set Mpψ : ℝ := max M1 0
    have hψ_bdd : ∀ x : Point d, |ψ x| ≤ Mψ := fun x => by
      by_cases hx : x ∈ closedBall (0 : Point d) 1
      · exact (hM0 x hx).trans (le_max_left _ _)
      · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          hx (ball_subset_closedBall (ball_subset_ball (by norm_num) (hψ_sub h)))
        rw [h0, abs_zero]; exact le_max_right _ _
    have hpψ_bdd : ∀ x : Point d, |partialDeriv i ψ x| ≤ Mpψ := fun x => by
      by_cases hx : x ∈ closedBall (0 : Point d) 1
      · exact (hM1 x hx).trans (le_max_left _ _)
      · have h0 : partialDeriv i ψ x = 0 := image_eq_zero_of_notMem_tsupport fun h =>
          hx (ball_subset_closedBall (ball_subset_ball (by norm_num) (hpψ_sub h)))
        rw [h0, abs_zero]; exact le_max_right _ _
    -- Step A: `∫_{B_{1/2}} g x i * ψ x = - ∫_{B_{1/2}} u x * partialDeriv i ψ x`
    have hstepA : (∫ x in innerBall d, g x i * ψ x) = -(∫ x in innerBall d, u x * partialDeriv i ψ x) := by
      have hvn_ibp : ∀ n : ℕ, (∫ x in innerBall d, gradient (v n) x i * ψ x) =
          -(∫ x in innerBall d, v n x * partialDeriv i ψ x) := fun n => by
        have hv1 : ContDiff ℝ 1 (v n) := (hv_test n).1.of_le (WithTop.coe_le_coe.mpr le_top)
        have h1 : (∫ x in innerBall d, gradient (v n) x i * ψ x) = ∫ x, partialDeriv i (v n) x * ψ x := by
          have heq : (fun x => gradient (v n) x i * ψ x) = fun x => partialDeriv i (v n) x * ψ x :=
            funext fun x => by rw [gradient_apply]
          rw [heq]
          exact setIntegral_eq_integral_of_tsupport_subset
            (show tsupport (partialDeriv i (v n) * ψ) ⊆ innerBall d from tsupport_mul_subset_right.trans hψ_sub)
        have h2 : (∫ x in innerBall d, v n x * partialDeriv i ψ x) = ∫ x, v n x * partialDeriv i ψ x :=
          setIntegral_eq_integral_of_tsupport_subset
            (show tsupport (v n * partialDeriv i ψ) ⊆ innerBall d from tsupport_mul_subset_right.trans hpψ_sub)
        rw [h1, h2]
        exact ibp_coord i isOpen_ball hv1.contDiffOn hψ1 hψ_comp hψ_sub
      have hdiff_le : ∀ n : ℕ,
          |(∫ x in innerBall d, g x i * ψ x) + ∫ x in innerBall d, u x * partialDeriv i ψ x| ≤
            (Mψ + Mpψ) * ∫ x in unitBall d, |v n x - u x| + ‖gradient (v n) x - g x‖ := fun n => by
        have hvn_u : IntegrableOn (v n) (unitBall d) volume :=
          ((hv_test n).1.continuous.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Point d) 1)).mono_set
            ball_subset_closedBall
        have hvn_grad : IntegrableOn (gradient (v n)) (unitBall d) volume := by
          have hv1 : ContDiff ℝ 1 (v n) := (hv_test n).1.of_le (WithTop.coe_le_coe.mpr le_top)
          have hfd : Continuous (fun x => fderiv ℝ (v n) x) := (hv1.fderiv_right (m := 0) (by norm_num)).continuous
          have hcg : Continuous (gradient (v n)) :=
            ((InnerProductSpace.toDual ℝ (Point d)).symm.continuous.comp hfd).congr fun x => by
              simp only [Function.comp_apply, ← toDual_gradient, LinearIsometryEquiv.symm_apply_apply]
          exact (hcg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : Point d) 1)).mono_set
            ball_subset_closedBall
        have hvn_gi : IntegrableOn (fun x => gradient (v n) x i) (innerBall d) volume :=
          IntegrableOn.mono_set (proj.integrable_comp hvn_grad) (ball_subset_ball (by norm_num))
        have hE_int : IntegrableOn (fun x => |v n x - u x| + ‖gradient (v n) x - g x‖) (unitBall d) volume :=
          (hvn_u.sub hu_int).abs.add (hvn_grad.sub hg_int).norm
        have hint_gψ : IntegrableOn (fun x => g x i * ψ x) (innerBall d) volume := by
          refine (hgi_int.norm.const_mul Mψ).mono'
            (hgi_int.aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hψ_bdd x) (abs_nonneg _)
        have hint_vgψ : IntegrableOn (fun x => gradient (v n) x i * ψ x) (innerBall d) volume := by
          refine (hvn_gi.norm.const_mul Mψ).mono'
            (hvn_gi.aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hψ_bdd x) (abs_nonneg _)
        have hint_up : IntegrableOn (fun x => u x * partialDeriv i ψ x) (innerBall d) volume := by
          refine ((hu_int.mono_set (ball_subset_ball (by norm_num))).norm.const_mul Mpψ).mono'
            ((hu_int.mono_set (ball_subset_ball (by norm_num))).aestronglyMeasurable.mul hpψ_cont.aestronglyMeasurable)
            (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hpψ_bdd x) (abs_nonneg _)
        have hint_vp : IntegrableOn (fun x => v n x * partialDeriv i ψ x) (innerBall d) volume := by
          refine ((hvn_u.mono_set (ball_subset_ball (by norm_num))).norm.const_mul Mpψ).mono'
            ((hvn_u.mono_set (ball_subset_ball (by norm_num))).aestronglyMeasurable.mul hpψ_cont.aestronglyMeasurable)
            (ae_of_all _ fun x => ?_)
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
          exact mul_le_mul_of_nonneg_right (hpψ_bdd x) (abs_nonneg _)
        have hrew : (∫ x in innerBall d, g x i * ψ x) + ∫ x in innerBall d, u x * partialDeriv i ψ x =
            (∫ x in innerBall d, (g x i - gradient (v n) x i) * ψ x) +
              ∫ x in innerBall d, (u x - v n x) * partialDeriv i ψ x := by
          have h1 : (∫ x in innerBall d, (g x i - gradient (v n) x i) * ψ x) =
              (∫ x in innerBall d, g x i * ψ x) - ∫ x in innerBall d, gradient (v n) x i * ψ x := by
            rw [← integral_sub hint_gψ hint_vgψ]
            refine setIntegral_congr_fun (measurableSet_innerBall d) fun _ _ => by ring
          have h2 : (∫ x in innerBall d, (u x - v n x) * partialDeriv i ψ x) =
              (∫ x in innerBall d, u x * partialDeriv i ψ x) - ∫ x in innerBall d, v n x * partialDeriv i ψ x := by
            rw [← integral_sub hint_up hint_vp]
            refine setIntegral_congr_fun (measurableSet_innerBall d) fun _ _ => by ring
          linarith [hvn_ibp n]
        rw [hrew]
        have hb1 : |∫ x in innerBall d, (g x i - gradient (v n) x i) * ψ x| ≤
            Mψ * ∫ x in unitBall d, |v n x - u x| + ‖gradient (v n) x - g x‖ := by
          calc |∫ x in innerBall d, (g x i - gradient (v n) x i) * ψ x|
              ≤ ∫ x in innerBall d, |(g x i - gradient (v n) x i) * ψ x| := abs_integral_le_integral_abs
            _ ≤ ∫ x in innerBall d, Mψ * (|v n x - u x| + ‖gradient (v n) x - g x‖) := by
                refine setIntegral_mono_on (by
                  have heq : (fun x => |(g x i - gradient (v n) x i) * ψ x|) =
                      fun x => |g x i * ψ x - gradient (v n) x i * ψ x| := by ext x; ring_nf
                  rw [heq]; exact (hint_gψ.sub hint_vgψ).abs)
                  ((hE_int.mono_set (ball_subset_ball (by norm_num))).const_mul Mψ)
                  (measurableSet_innerBall d) fun x _ => ?_
                have hcoord : |g x i - gradient (v n) x i| ≤ ‖gradient (v n) x - g x‖ := by
                  rw [abs_sub_comm]
                  simpa [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (gradient (v n) x - g x) i
                rw [abs_mul, mul_comm]
                exact mul_le_mul (hψ_bdd x) (hcoord.trans (by linarith [abs_nonneg (v n x - u x)]))
                  (abs_nonneg _) (le_max_right _ _)
            _ ≤ ∫ x in unitBall d, Mψ * (|v n x - u x| + ‖gradient (v n) x - g x‖) :=
                setIntegral_mono_set (hE_int.const_mul Mψ)
                  (ae_of_all _ fun x => mul_nonneg (le_max_right _ _)
                    (add_nonneg (abs_nonneg _) (norm_nonneg _)))
                  (Eventually.of_forall (ball_subset_ball (by norm_num)))
            _ = Mψ * ∫ x in unitBall d, |v n x - u x| + ‖gradient (v n) x - g x‖ :=
                integral_const_mul _ _
        have hb2 : |∫ x in innerBall d, (u x - v n x) * partialDeriv i ψ x| ≤
            Mpψ * ∫ x in unitBall d, |v n x - u x| + ‖gradient (v n) x - g x‖ := by
          calc |∫ x in innerBall d, (u x - v n x) * partialDeriv i ψ x|
              ≤ ∫ x in innerBall d, |(u x - v n x) * partialDeriv i ψ x| := abs_integral_le_integral_abs
            _ ≤ ∫ x in innerBall d, Mpψ * (|v n x - u x| + ‖gradient (v n) x - g x‖) := by
                refine setIntegral_mono_on (by
                  have heq : (fun x => |(u x - v n x) * partialDeriv i ψ x|) =
                      fun x => |u x * partialDeriv i ψ x - v n x * partialDeriv i ψ x| := by ext x; ring_nf
                  rw [heq]; exact (hint_up.sub hint_vp).abs)
                  ((hE_int.mono_set (ball_subset_ball (by norm_num))).const_mul Mpψ)
                  (measurableSet_innerBall d) fun x _ => ?_
                rw [abs_mul, abs_sub_comm (u x) (v n x), mul_comm]
                exact mul_le_mul (hpψ_bdd x) (by linarith [norm_nonneg (gradient (v n) x - g x)])
                  (abs_nonneg _) (le_max_right _ _)
            _ ≤ ∫ x in unitBall d, Mpψ * (|v n x - u x| + ‖gradient (v n) x - g x‖) :=
                setIntegral_mono_set (hE_int.const_mul Mpψ)
                  (ae_of_all _ fun x => mul_nonneg (le_max_right _ _)
                    (add_nonneg (abs_nonneg _) (norm_nonneg _)))
                  (Eventually.of_forall (ball_subset_ball (by norm_num)))
            _ = Mpψ * ∫ x in unitBall d, |v n x - u x| + ‖gradient (v n) x - g x‖ :=
                integral_const_mul _ _
        calc |(∫ x in innerBall d, (g x i - gradient (v n) x i) * ψ x) +
                ∫ x in innerBall d, (u x - v n x) * partialDeriv i ψ x|
            ≤ |∫ x in innerBall d, (g x i - gradient (v n) x i) * ψ x| +
                |∫ x in innerBall d, (u x - v n x) * partialDeriv i ψ x| := abs_add_le _ _
          _ ≤ (Mψ + Mpψ) * ∫ x in unitBall d, |v n x - u x| + ‖gradient (v n) x - g x‖ := by linarith
      have hle0 : |(∫ x in innerBall d, g x i * ψ x) + ∫ x in innerBall d, u x * partialDeriv i ψ x| ≤ 0 :=
        le_of_tendsto_of_tendsto' tendsto_const_nhds
          (by simpa using hv_lim.const_mul (Mψ + Mpψ)) hdiff_le
      linarith [abs_eq_zero.mp (le_antisymm hle0 (abs_nonneg _))]
    -- Step B: Substitute `u = -G * f`, regularize via `greenEps`, IBP in `x`, and take `ε → 0⁺`
    have hstepB : -(∫ x in innerBall d, u x * partialDeriv i ψ x) =
        -(∫ x in innerBall d, (∫ y in unitBall d, gradXGreenSing d x y i * f y) * ψ x) := by
      -- First rewrite LHS using `green_repr_u`
      have hLHS_eq : -(∫ x in innerBall d, u x * partialDeriv i ψ x) =
          ∫ p : Point d × Point d, partialDeriv i ψ p.1 * (f p.2 * greenSing d p.1 p.2) ∂(μ1.prod μ2) := by
        have h1 : -(∫ x in innerBall d, u x * partialDeriv i ψ x) =
            ∫ x in innerBall d, partialDeriv i ψ x * ∫ y in unitBall d, f y * greenSing d x y := by
          rw [← integral_neg]
          refine integral_congr_ae (hu_repr.mono fun x hx => ?_)
          dsimp only
          rw [hx, neg_mul, neg_neg, mul_comm]
          congr 1
          refine setIntegral_congr_fun (measurableSet_unitBall d) fun _ _ => mul_comm _ _
        have hint_s : Integrable (fun p : Point d × Point d =>
            partialDeriv i ψ p.1 * (f p.2 * greenSing d p.1 p.2)) (μ1.prod μ2) := by
          refine (hdom_u.const_mul Mpψ).mono'
            ((hpψ_cont.aestronglyMeasurable.comp_fst).mul
              (hf_int.aestronglyMeasurable.comp_snd.mul (measurable_greenSing d).aestronglyMeasurable)) ?_
          filter_upwards [ae_ne_prod_inner_unit (by omega),
            Measure.ae_prod_iff_ae_ae (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet) |>.mpr
              (ae_restrict_of_forall_mem (measurableSet_innerBall d) fun x hx =>
                ae_restrict_of_forall_mem (measurableSet_unitBall d) fun y hy => ⟨hx, hy⟩)] with p hne hp
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          calc |partialDeriv i ψ p.1| * (|f p.2| * |greenSing d p.1 p.2|)
              ≤ Mpψ * (|f p.2| * greenDom d (p.1 - p.2)) :=
                mul_le_mul (hpψ_bdd p.1)
                  (mul_le_mul_of_nonneg_left (abs_greenSing_le_greenDom hd hp.1 hp.2 hne) (abs_nonneg _))
                  (by positivity) (le_max_right _ _)
            _ = Mpψ * (greenDom d (p.1 - p.2) * |f p.2|) := by ring
        rw [h1, integral_prod _ hint_s]
        refine setIntegral_congr_fun (measurableSet_innerBall d) fun x _ => ?_
        dsimp only [μ2]
        rw [integral_const_mul]
      -- Second rewrite RHS as product integral
      have hRHS_eq : -(∫ x in innerBall d, (∫ y in unitBall d, gradXGreenSing d x y i * f y) * ψ x) =
          -(∫ p : Point d × Point d, ψ p.1 * (f p.2 * gradXGreenSing d p.1 p.2 i) ∂(μ1.prod μ2)) := by
        have hint_gs : Integrable (fun p : Point d × Point d =>
            ψ p.1 * (f p.2 * gradXGreenSing d p.1 p.2 i)) (μ1.prod μ2) := by
          refine (hdom_g.const_mul Mψ).mono'
            ((hψ_cd.continuous.aestronglyMeasurable.comp_fst).mul
              (hf_int.aestronglyMeasurable.comp_snd.mul (measurable_gradXGreenSing d i).aestronglyMeasurable)) ?_
          filter_upwards [ae_ne_prod_inner_unit (by omega),
            Measure.ae_prod_iff_ae_ae (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet) |>.mpr
              (ae_restrict_of_forall_mem (measurableSet_innerBall d) fun x hx =>
                ae_restrict_of_forall_mem (measurableSet_unitBall d) fun y hy => ⟨hx, hy⟩)] with p hne hp
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          have hcoord : |gradXGreenSing d p.1 p.2 i| ≤ gradDomConst d * ‖p.1 - p.2‖ ^ (1 - (d : ℝ)) := by
            refine le_of_tendsto (tendsto_partialDeriv_x_greenEps i hp.1 hp.2 hne).abs ?_
            filter_upwards [self_mem_nhdsWithin] with ε hε
            exact abs_partialDeriv_x_greenEps_le hd hε i hp.1 hp.2 hne
          calc |ψ p.1| * (|f p.2| * |gradXGreenSing d p.1 p.2 i|)
              ≤ Mψ * (|f p.2| * (gradDomConst d * ‖p.1 - p.2‖ ^ (1 - (d : ℝ)))) :=
                mul_le_mul (hψ_bdd p.1) (mul_le_mul_of_nonneg_left hcoord (abs_nonneg _))
                  (by positivity) (le_max_right _ _)
            _ = Mψ * (gradDomConst d * ‖p.1 - p.2‖ ^ (1 - (d : ℝ)) * |f p.2|) := by ring
        congr 1
        rw [integral_prod _ hint_gs]
        refine setIntegral_congr_fun (measurableSet_innerBall d) fun x _ => ?_
        dsimp only [μ2]
        rw [mul_comm, integral_const_mul]
        congr 1
        refine setIntegral_congr_fun (measurableSet_unitBall d) fun _ _ => mul_comm _ _
      rw [hLHS_eq, hRHS_eq]
      -- Connect via `ε ∈ Ioo 0 1` and `ibp_coord` in `x`
      let Aeps : ℝ → ℝ := fun ε =>
        ∫ p : Point d × Point d, partialDeriv i ψ p.1 * (f p.2 * greenEps d ε p.1 p.2) ∂(μ1.prod μ2)
      let Beps : ℝ → ℝ := fun ε =>
        -(∫ p : Point d × Point d, ψ p.1 * (f p.2 * partialDeriv i (fun z => greenEps d ε z p.2) p.1) ∂(μ1.prod μ2))
      have hAB_eq : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → Aeps ε = Beps ε := fun ε hε hε1 => by
        dsimp [Aeps, Beps]
        have hGe_meas : Measurable (fun p : Point d × Point d => greenEps d ε p.1 p.2) := by
          have h1 : Continuous (fun p : Point d × Point d => phiEps d ε (p.1 - p.2)) :=
            (contDiff_phiEps hε).continuous.comp (continuous_fst.sub continuous_snd)
          have hQ : Measurable (fun p : Point d × Point d => refQ p.1 p.2 + ε ^ 2) :=
            contDiffOn_refQ_prod.continuous.measurable.add measurable_const
          have h2 : Measurable (fun p : Point d × Point d => refHEps d ε p.1 p.2) := by
            unfold refHEps; split_ifs
            · exact measurable_const.mul (Real.measurable_log.comp hQ)
            · exact measurable_const.mul (hQ.pow_const _)
          exact h1.measurable.sub h2
        have hA_int : Integrable (fun p : Point d × Point d =>
            partialDeriv i ψ p.1 * (f p.2 * greenEps d ε p.1 p.2)) (μ1.prod μ2) := by
          refine (hdom_u.const_mul Mpψ).mono'
            ((hpψ_cont.aestronglyMeasurable.comp_fst).mul
              (hf_int.aestronglyMeasurable.comp_snd.mul hGe_meas.aestronglyMeasurable)) ?_
          filter_upwards [ae_ne_prod_inner_unit (by omega),
            Measure.ae_prod_iff_ae_ae (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet) |>.mpr
              (ae_restrict_of_forall_mem (measurableSet_innerBall d) fun x hx =>
                ae_restrict_of_forall_mem (measurableSet_unitBall d) fun y hy => ⟨hx, hy⟩)] with p hne hp
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          calc |partialDeriv i ψ p.1| * (|f p.2| * |greenEps d ε p.1 p.2|)
              ≤ Mpψ * (|f p.2| * greenDom d (p.1 - p.2)) :=
                mul_le_mul (hpψ_bdd p.1)
                  (mul_le_mul_of_nonneg_left (abs_greenEps_le_greenDom hd hε.le hε1 hp.1 hp.2 hne) (abs_nonneg _))
                  (by positivity) (le_max_right _ _)
            _ = Mpψ * (greenDom d (p.1 - p.2) * |f p.2|) := by ring
        have hPGe_meas : AEStronglyMeasurable
            (fun p : Point d × Point d => partialDeriv i (fun z => greenEps d ε z p.2) p.1) (μ1.prod μ2) := by
          have hm_rhs : Measurable (fun p : Point d × Point d =>
              partialDeriv i (phiEps d ε) (p.1 - p.2) -
                (if d = 2 then -(2 * cConst 2) * (refQ p.1 p.2 + ε ^ 2)⁻¹
                 else -((d : ℝ) - 2) * cConst d * (refQ p.1 p.2 + ε ^ 2) ^ (-(d : ℝ) / 2)) *
                  (‖p.2‖ ^ 2 * p.1 i - p.2 i)) := by
            have h1 : Continuous (fun p : Point d × Point d => partialDeriv i (phiEps d ε) (p.1 - p.2)) :=
              (contDiff_partialDeriv (n := 0) i ((contDiff_phiEps hε).of_le (WithTop.coe_le_coe.mpr le_top))).continuous.comp
                (continuous_fst.sub continuous_snd)
            have hQ : Measurable (fun p : Point d × Point d => refQ p.1 p.2 + ε ^ 2) :=
              contDiffOn_refQ_prod.continuous.measurable.add measurable_const
            have hx : Measurable (fun p : Point d × Point d => p.1 i) :=
              ((EuclideanSpace.proj i : Point d →L[ℝ] ℝ).continuous.comp continuous_fst).measurable
            have hy : Measurable (fun p : Point d × Point d => p.2 i) :=
              ((EuclideanSpace.proj i : Point d →L[ℝ] ℝ).continuous.comp continuous_snd).measurable
            have hny : Measurable (fun p : Point d × Point d => ‖p.2‖ ^ 2) :=
              ((continuous_norm.comp continuous_snd).pow 2).measurable
            split_ifs
            · exact h1.measurable.sub ((measurable_const.mul hQ.inv).mul ((hny.mul hx).sub hy))
            · exact h1.measurable.sub ((measurable_const.mul (hQ.pow_const _)).mul ((hny.mul hx).sub hy))
          exact hm_rhs.aestronglyMeasurable.congr (by
            filter_upwards [Measure.ae_prod_iff_ae_ae (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet) |>.mpr
              (ae_restrict_of_forall_mem (measurableSet_innerBall d) fun x hx =>
                ae_restrict_of_forall_mem (measurableSet_unitBall d) fun y hy => ⟨hx, hy⟩)] with p hp
            exact (partialDeriv_x_greenEps hε i hp.1 hp.2).symm)
        have hB_int : Integrable (fun p : Point d × Point d =>
            ψ p.1 * (f p.2 * partialDeriv i (fun z => greenEps d ε z p.2) p.1)) (μ1.prod μ2) := by
          refine (hdom_g.const_mul Mψ).mono'
            ((hψ_cd.continuous.aestronglyMeasurable.comp_fst).mul
              (hf_int.aestronglyMeasurable.comp_snd.mul hPGe_meas)) ?_
          filter_upwards [ae_ne_prod_inner_unit (by omega),
            Measure.ae_prod_iff_ae_ae (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet) |>.mpr
              (ae_restrict_of_forall_mem (measurableSet_innerBall d) fun x hx =>
                ae_restrict_of_forall_mem (measurableSet_unitBall d) fun y hy => ⟨hx, hy⟩)] with p hne hp
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          calc |ψ p.1| * (|f p.2| * |partialDeriv i (fun z => greenEps d ε z p.2) p.1|)
              ≤ Mψ * (|f p.2| * (gradDomConst d * ‖p.1 - p.2‖ ^ (1 - (d : ℝ)))) :=
                mul_le_mul (hψ_bdd p.1)
                  (mul_le_mul_of_nonneg_left (abs_partialDeriv_x_greenEps_le hd hε i hp.1 hp.2 hne) (abs_nonneg _))
                  (by positivity) (le_max_right _ _)
            _ = Mψ * (gradDomConst d * ‖p.1 - p.2‖ ^ (1 - (d : ℝ)) * |f p.2|) := by ring
        rw [integral_prod_symm _ hA_int, integral_prod_symm _ hB_int, ← integral_neg]
        refine setIntegral_congr_fun (measurableSet_unitBall d) fun y hy => ?_
        have hGx_cd : ContDiffOn ℝ 1 (fun z : Point d => greenEps d ε z y) (innerBall d) := by
          have hphi : ContDiff ℝ 1 (fun z : Point d => phiEps d ε (z - y)) :=
            ((contDiff_phiEps hε).of_le (WithTop.coe_le_coe.mpr le_top)).comp (contDiff_id.sub contDiff_const)
          have hQ_cd : ContDiff ℝ 1 (fun z : Point d => refQ z y + ε ^ 2) :=
            ((contDiffOn_refQ_prod.comp (contDiff_id.prodMk contDiff_const)).add contDiff_const).of_le
              (WithTop.coe_le_coe.mpr le_top)
          have hQ_ne : ∀ z ∈ innerBall d, refQ z y + ε ^ 2 ≠ 0 := fun z hz => by
            have := (refQ_bounds hz (ball_subset_closedBall hy |> fun h => by simpa [mem_closedBall] using h)).1
            linarith [sq_nonneg ε]
          have href : ContDiffOn ℝ 1 (fun z : Point d => refHEps d ε z y) (innerBall d) := by
            unfold refHEps; split_ifs
            · exact contDiffOn_const.mul (hQ_cd.contDiffOn.log hQ_ne)
            · exact contDiffOn_const.mul (hQ_cd.contDiffOn.rpow_const_of_ne hQ_ne)
          exact hphi.contDiffOn.sub href
        have hibp_x : (∫ x in innerBall d, greenEps d ε x y * partialDeriv i ψ x) =
            -(∫ x in innerBall d, partialDeriv i (fun z => greenEps d ε z y) x * ψ x) := by
          have h1 : (∫ x in innerBall d, greenEps d ε x y * partialDeriv i ψ x) =
              ∫ x, greenEps d ε x y * partialDeriv i ψ x :=
            setIntegral_eq_integral_of_tsupport_subset
              (show tsupport ((fun x => greenEps d ε x y) * partialDeriv i ψ) ⊆ innerBall d from
                tsupport_mul_subset_right.trans hpψ_sub)
          have h2 : (∫ x in innerBall d, partialDeriv i (fun z => greenEps d ε z y) x * ψ x) =
              ∫ x, partialDeriv i (fun z => greenEps d ε z y) x * ψ x :=
            setIntegral_eq_integral_of_tsupport_subset
              (show tsupport ((partialDeriv i fun z => greenEps d ε z y) * ψ) ⊆ innerBall d from
                tsupport_mul_subset_right.trans hψ_sub)
          rw [h1, h2]
          linarith [ibp_coord i isOpen_ball hGx_cd hψ1 hψ_comp hψ_sub]
        dsimp only [μ1]
        have hL : (∫ x in innerBall d, partialDeriv i ψ x * (f y * greenEps d ε x y)) =
            f y * ∫ x in innerBall d, greenEps d ε x y * partialDeriv i ψ x := by
          rw [← integral_const_mul]
          refine setIntegral_congr_fun (measurableSet_innerBall d) fun _ _ => by ring
        have hR : -(∫ x in innerBall d, ψ x * (f y * partialDeriv i (fun z => greenEps d ε z y) x)) =
            f y * -(∫ x in innerBall d, partialDeriv i (fun z => greenEps d ε z y) x * ψ x) := by
          rw [mul_neg, ← integral_const_mul]
          congr 1
          refine setIntegral_congr_fun (measurableSet_innerBall d) fun _ _ => by ring
        rw [hL, hR, hibp_x]
      have hA_lim : Tendsto Aeps (𝓝[>] 0)
          (𝓝 (∫ p : Point d × Point d, partialDeriv i ψ p.1 * (f p.2 * greenSing d p.1 p.2) ∂(μ1.prod μ2))) := by
        refine tendsto_integral_filter_of_dominated_convergence
          (fun p => Mpψ * (greenDom d (p.1 - p.2) * |f p.2|)) ?_ ?_ (hdom_u.const_mul Mpψ) ?_
        · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
          have hGe_meas : Measurable (fun p : Point d × Point d => greenEps d ε p.1 p.2) := by
            have h1 : Continuous (fun p : Point d × Point d => phiEps d ε (p.1 - p.2)) :=
              (contDiff_phiEps hε.1).continuous.comp (continuous_fst.sub continuous_snd)
            have hQ : Measurable (fun p : Point d × Point d => refQ p.1 p.2 + ε ^ 2) :=
              contDiffOn_refQ_prod.continuous.measurable.add measurable_const
            have h2 : Measurable (fun p : Point d × Point d => refHEps d ε p.1 p.2) := by
              unfold refHEps; split_ifs
              · exact measurable_const.mul (Real.measurable_log.comp hQ)
              · exact measurable_const.mul (hQ.pow_const _)
            exact h1.measurable.sub h2
          exact (hpψ_cont.aestronglyMeasurable.comp_fst).mul
            (hf_int.aestronglyMeasurable.comp_snd.mul hGe_meas.aestronglyMeasurable)
        · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
          filter_upwards [ae_ne_prod_inner_unit (by omega),
            Measure.ae_prod_iff_ae_ae (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet) |>.mpr
              (ae_restrict_of_forall_mem (measurableSet_innerBall d) fun x hx =>
                ae_restrict_of_forall_mem (measurableSet_unitBall d) fun y hy => ⟨hx, hy⟩)] with p hne hp
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          calc |partialDeriv i ψ p.1| * (|f p.2| * |greenEps d ε p.1 p.2|)
              ≤ Mpψ * (|f p.2| * greenDom d (p.1 - p.2)) :=
                mul_le_mul (hpψ_bdd p.1)
                  (mul_le_mul_of_nonneg_left (abs_greenEps_le_greenDom hd hε.1.le hε.2.le hp.1 hp.2 hne) (abs_nonneg _))
                  (by positivity) (le_max_right _ _)
            _ = Mpψ * (greenDom d (p.1 - p.2) * |f p.2|) := by ring
        · filter_upwards [ae_ne_prod_inner_unit (by omega),
            Measure.ae_prod_iff_ae_ae (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet) |>.mpr
              (ae_restrict_of_forall_mem (measurableSet_innerBall d) fun x hx =>
                ae_restrict_of_forall_mem (measurableSet_unitBall d) fun y hy => ⟨hx, hy⟩)] with p hne hp
          exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_greenEps hp.1 hp.2 hne))
      have hB_lim : Tendsto Beps (𝓝[>] 0)
          (𝓝 (-(∫ p : Point d × Point d, ψ p.1 * (f p.2 * gradXGreenSing d p.1 p.2 i) ∂(μ1.prod μ2)))) := by
        apply Tendsto.neg
        refine tendsto_integral_filter_of_dominated_convergence
          (fun p => Mψ * (gradDomConst d * ‖p.1 - p.2‖ ^ (1 - (d : ℝ)) * |f p.2|)) ?_ ?_
          (hdom_g.const_mul Mψ) ?_
        · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
          have hPGe_meas : AEStronglyMeasurable
              (fun p : Point d × Point d => partialDeriv i (fun z => greenEps d ε z p.2) p.1) (μ1.prod μ2) := by
            have hm_rhs : Measurable (fun p : Point d × Point d =>
                partialDeriv i (phiEps d ε) (p.1 - p.2) -
                  (if d = 2 then -(2 * cConst 2) * (refQ p.1 p.2 + ε ^ 2)⁻¹
                   else -((d : ℝ) - 2) * cConst d * (refQ p.1 p.2 + ε ^ 2) ^ (-(d : ℝ) / 2)) *
                    (‖p.2‖ ^ 2 * p.1 i - p.2 i)) := by
              have h1 : Continuous (fun p : Point d × Point d => partialDeriv i (phiEps d ε) (p.1 - p.2)) :=
                (contDiff_partialDeriv (n := 0) i ((contDiff_phiEps hε.1).of_le (WithTop.coe_le_coe.mpr le_top))).continuous.comp
                  (continuous_fst.sub continuous_snd)
              have hQ : Measurable (fun p : Point d × Point d => refQ p.1 p.2 + ε ^ 2) :=
                contDiffOn_refQ_prod.continuous.measurable.add measurable_const
              have hx : Measurable (fun p : Point d × Point d => p.1 i) :=
                ((EuclideanSpace.proj i : Point d →L[ℝ] ℝ).continuous.comp continuous_fst).measurable
              have hy : Measurable (fun p : Point d × Point d => p.2 i) :=
                ((EuclideanSpace.proj i : Point d →L[ℝ] ℝ).continuous.comp continuous_snd).measurable
              have hny : Measurable (fun p : Point d × Point d => ‖p.2‖ ^ 2) :=
                ((continuous_norm.comp continuous_snd).pow 2).measurable
              split_ifs
              · exact h1.measurable.sub ((measurable_const.mul hQ.inv).mul ((hny.mul hx).sub hy))
              · exact h1.measurable.sub ((measurable_const.mul (hQ.pow_const _)).mul ((hny.mul hx).sub hy))
            exact hm_rhs.aestronglyMeasurable.congr (by
              filter_upwards [Measure.ae_prod_iff_ae_ae (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet) |>.mpr
                (ae_restrict_of_forall_mem (measurableSet_innerBall d) fun x hx =>
                  ae_restrict_of_forall_mem (measurableSet_unitBall d) fun y hy => ⟨hx, hy⟩)] with p hp
              exact (partialDeriv_x_greenEps hε.1 i hp.1 hp.2).symm)
          exact (hψ_cd.continuous.aestronglyMeasurable.comp_fst).mul
            (hf_int.aestronglyMeasurable.comp_snd.mul hPGe_meas)
        · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
          filter_upwards [ae_ne_prod_inner_unit (by omega),
            Measure.ae_prod_iff_ae_ae (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet) |>.mpr
              (ae_restrict_of_forall_mem (measurableSet_innerBall d) fun x hx =>
                ae_restrict_of_forall_mem (measurableSet_unitBall d) fun y hy => ⟨hx, hy⟩)] with p hne hp
          rw [Real.norm_eq_abs, abs_mul, abs_mul]
          calc |ψ p.1| * (|f p.2| * |partialDeriv i (fun z => greenEps d ε z p.2) p.1|)
              ≤ Mψ * (|f p.2| * (gradDomConst d * ‖p.1 - p.2‖ ^ (1 - (d : ℝ)))) :=
                mul_le_mul (hψ_bdd p.1)
                  (mul_le_mul_of_nonneg_left (abs_partialDeriv_x_greenEps_le hd hε.1 i hp.1 hp.2 hne) (abs_nonneg _))
                  (by positivity) (le_max_right _ _)
            _ = Mψ * (gradDomConst d * ‖p.1 - p.2‖ ^ (1 - (d : ℝ)) * |f p.2|) := by ring
        · filter_upwards [ae_ne_prod_inner_unit (by omega),
            Measure.ae_prod_iff_ae_ae (isOpen_ball.measurableSet.prod isOpen_ball.measurableSet) |>.mpr
              (ae_restrict_of_forall_mem (measurableSet_innerBall d) fun x hx =>
                ae_restrict_of_forall_mem (measurableSet_unitBall d) fun y hy => ⟨hx, hy⟩)] with p hne hp
          exact tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_partialDeriv_x_greenEps i hp.1 hp.2 hne))
      have hev_AB : Aeps =ᶠ[𝓝[>] 0] Beps := by
        filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
        exact hAB_eq ε hε.1 hε.2.le
      exact tendsto_nhds_unique (hA_lim.congr' hev_AB) hB_lim
    -- Combine Step A + Step B
    have hint1 : IntegrableOn (fun x => g x i * ψ x) (innerBall d) volume := by
      refine (hgi_int.norm.const_mul Mψ).mono'
        (hgi_int.aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hψ_bdd x) (abs_nonneg _)
    have hint2 : IntegrableOn (fun x => (∫ y in unitBall d, gradXGreenSing d x y i * f y) * ψ x)
        (innerBall d) volume := by
      refine (hint_gpot.norm.const_mul Mψ).mono'
        (hint_gpot.aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
      rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hψ_bdd x) (abs_nonneg _)
    calc (∫ x in innerBall d, (g x i + ∫ y in unitBall d, gradXGreenSing d x y i * f y) * ψ x)
        = (∫ x in innerBall d, (g x i * ψ x + (∫ y in unitBall d, gradXGreenSing d x y i * f y) * ψ x)) :=
          setIntegral_congr_fun (measurableSet_innerBall d) fun _ _ => by ring
      _ = (∫ x in innerBall d, g x i * ψ x) +
            ∫ x in innerBall d, (∫ y in unitBall d, gradXGreenSing d x y i * f y) * ψ x :=
          integral_add hint1 hint2
      _ = 0 := by linarith
  filter_upwards [hae0] with x hx
  linarith

/-! ### Module 5: Endpoint weak-Lp estimates, 2D exponential integrability, and `main_proof` -/

private lemma weakLpBound_mono_K {d : ℕ} {s : Set (Point d)} {v : Point d → ℝ} {p K K' : ℝ}
    (h : weakLpBound s v p K) (hK : K ≤ K') : weakLpBound s v p K' := fun t ht =>
  (h t ht).trans (ENNReal.ofReal_le_ofReal hK)

private lemma weakLpBound_mono_ae {d : ℕ} {s : Set (Point d)} (hs : MeasurableSet s)
    {v w : Point d → ℝ} {p K : ℝ}
    (hp : 0 < p) (hvw : ∀ᵐ x ∂(volume.restrict s), |v x| ≤ |w x|)
    (hw : weakLpBound s w p K) : weakLpBound s v p K := fun t ht => by
  have hmeas_le : volume {x : Point d | x ∈ s ∧ t < |v x|} ≤
      volume {x : Point d | x ∈ s ∧ t < |w x|} := by
    have hdiff : volume ({x : Point d | x ∈ s ∧ t < |v x|} \ {x : Point d | x ∈ s ∧ t < |w x|}) = 0 := by
      have hsub : {x : Point d | x ∈ s ∧ t < |v x|} \ {x : Point d | x ∈ s ∧ t < |w x|} ⊆
          {x : Point d | x ∈ s ∧ ¬(|v x| ≤ |w x|)} := fun x hx => by
        refine ⟨hx.1.1, fun hle => hx.2 ⟨hx.1.1, lt_of_lt_of_le hx.1.2 hle⟩⟩
      refine measure_mono_null hsub ?_
      rw [ae_restrict_iff' hs, ae_iff] at hvw
      refine measure_mono_null (fun x hx => ?_) hvw
      intro h; exact hx.2 (h hx.1)
    calc volume {x : Point d | x ∈ s ∧ t < |v x|}
        ≤ volume ({x : Point d | x ∈ s ∧ t < |w x|} ∪
            ({x : Point d | x ∈ s ∧ t < |v x|} \ {x : Point d | x ∈ s ∧ t < |w x|})) :=
          measure_mono (fun x hx => by by_cases hw' : x ∈ {x : Point d | x ∈ s ∧ t < |w x|}; exact Or.inl hw'; exact Or.inr ⟨hx, hw'⟩)
      _ ≤ volume {x : Point d | x ∈ s ∧ t < |w x|} +
            volume ({x : Point d | x ∈ s ∧ t < |v x|} \ {x : Point d | x ∈ s ∧ t < |w x|}) :=
          measure_union_le _ _
      _ = volume {x : Point d | x ∈ s ∧ t < |w x|} := by rw [hdiff, add_zero]
  exact (mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hmeas_le (inv_nonneg.mpr hp.le)) bot_le).trans (hw t ht)

private lemma weakLpBound_const_mul {d : ℕ} {s : Set (Point d)} {w : Point d → ℝ} {p K c : ℝ}
    (hc : 0 < c) (hw : weakLpBound s w p K) :
    weakLpBound s (fun x => c * w x) p (c * K) := fun t ht => by
  have hset : {x : Point d | x ∈ s ∧ t < |c * w x|} = {x : Point d | x ∈ s ∧ t / c < |w x|} := by
    ext x; simp only [Set.mem_ofPred_eq, abs_mul, abs_of_pos hc, div_lt_iff₀ hc, mul_comm |w x| c]
  rw [hset]
  have h1 := hw (t / c) (div_pos ht hc)
  have htc : ENNReal.ofReal t = ENNReal.ofReal c * ENNReal.ofReal (t / c) := by
    rw [← ENNReal.ofReal_mul hc.le, mul_div_cancel₀ t hc.ne']
  rw [htc, mul_assoc]
  calc ENNReal.ofReal c * (ENNReal.ofReal (t / c) * (volume {x : Point d | x ∈ s ∧ t / c < |w x|}) ^ p⁻¹)
      ≤ ENNReal.ofReal c * ENNReal.ofReal K := mul_le_mul_of_nonneg_left h1 bot_le
    _ = ENNReal.ofReal (c * K) := (ENNReal.ofReal_mul hc.le).symm

/-- Unified Hedberg split-radius + Markov + Tonelli weak-`L^{d/(d-α)}` bound for Riesz potentials. -/
private lemma weakLp_riesz {d : ℕ} (hd : 2 ≤ d) {α : ℝ} (hα : 0 < α) (hαd : α < (d : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : Point d → ℝ), IntegrableOn h (unitBall d) volume →
      (∀ y, 0 ≤ h y) →
      weakLpBound (innerBall d) (fun x => ∫ y in unitBall d, ‖x - y‖ ^ (α - (d : ℝ)) * h y)
        ((d : ℝ) / ((d : ℝ) - α)) (C * ∫ y in unitBall d, h y) := by
  have hda : 0 < (d : ℝ) - α := sub_pos.mpr hαd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  set I1 : ℝ := ∫ z in unitBall d, ‖z‖ ^ (α - (d : ℝ))
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg z) _
  set cα : ℝ := I1 + 1
  have hcα_pos : 0 < cα := by linarith
  set C : ℝ := (2 * cα * (2 : ℝ) ^ (α / ((d : ℝ) - α))) ^ (((d : ℝ) - α) / (d : ℝ))
  have hC_pos : 0 < C := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨C, hC_pos, fun h hh_int hh_nn t ht => ?_⟩
  set A : ℝ := ∫ y in unitBall d, h y
  have hA_nn : 0 ≤ A := integral_nonneg hh_nn
  have hpinv : (((d : ℝ) / ((d : ℝ) - α))⁻¹) = ((d : ℝ) - α) / (d : ℝ) := inv_div _ _
  rw [hpinv]
  by_cases hA0 : A = 0
  · have hh0 : ∀ᵐ y ∂(volume.restrict (unitBall d)), h y = 0 :=
      (integral_eq_zero_iff_of_nonneg hh_nn hh_int).mp hA0
    have hE_empty : {x : Point d | x ∈ innerBall d ∧
        t < |∫ y in unitBall d, ‖x - y‖ ^ (α - (d : ℝ)) * h y|} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro _
      have hint0 : (∫ y in unitBall d, ‖x - y‖ ^ (α - (d : ℝ)) * h y) = 0 :=
        integral_eq_zero_of_ae (hh0.mono fun y hy => by simp [hy])
      rw [hint0, abs_zero]; exact ht.le
    rw [hE_empty, measure_empty, ENNReal.zero_rpow_of_pos (div_pos hda hd_pos), mul_zero]
    exact bot_le
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
    set R : ℝ := (2 * A / t) ^ (1 / ((d : ℝ) - α))
    have hR_pos : 0 < R := Real.rpow_pos_of_pos (div_pos (by linarith) ht) _
    have hR_far : R ^ (α - (d : ℝ)) = t / (2 * A) := by
      dsimp [R]
      rw [← Real.rpow_mul (div_nonneg (by linarith) ht.le),
        show 1 / ((d : ℝ) - α) * (α - (d : ℝ)) = -1 by field_simp [hda.ne']; ring,
        Real.rpow_neg_one, inv_div]
    have hR_near : R ^ α = (2 * A / t) ^ (α / ((d : ℝ) - α)) := by
      dsimp [R]
      rw [← Real.rpow_mul (div_nonneg (by linarith) ht.le)]
      congr 1; ring
    let F : Point d → ℝ≥0∞ := fun x =>
      ∫⁻ y in unitBall d, (ball x R).indicator (fun y => ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y)) y
    have hprod_meas : AEMeasurable (fun p : Point d × Point d =>
        (ball p.1 R).indicator (fun y => ENNReal.ofReal (‖p.1 - y‖ ^ (α - (d : ℝ)) * h y)) p.2)
        ((volume.restrict (innerBall d)).prod (volume.restrict (unitBall d))) := by
      have hopen : MeasurableSet {p : Point d × Point d | dist p.2 p.1 < R} :=
        (isOpen_lt (continuous_snd.dist continuous_fst) continuous_const).measurableSet
      have hval : AEMeasurable (fun p : Point d × Point d =>
          ENNReal.ofReal (‖p.1 - p.2‖ ^ (α - (d : ℝ)) * h p.2))
          ((volume.restrict (innerBall d)).prod (volume.restrict (unitBall d))) :=
        ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.pow_const _ |>.aemeasurable.mul
          hh_int.aestronglyMeasurable.aemeasurable.comp_snd).ennreal_ofReal
      exact (hval.indicator hopen).congr (ae_of_all _ fun p => by
        by_cases hp : dist p.2 p.1 < R <;> simp [Set.indicator, mem_ball, hp])
    have hF_meas : AEMeasurable F (volume.restrict (innerBall d)) :=
      hprod_meas.lintegral_prod_right'
    have hE_sub : {x : Point d | x ∈ innerBall d ∧
        t < |∫ y in unitBall d, ‖x - y‖ ^ (α - (d : ℝ)) * h y|} ⊆
        {x : Point d | x ∈ innerBall d ∧ ENNReal.ofReal (t / 2) ≤ F x} := by
      rintro x ⟨hx_in, hxt⟩
      refine ⟨hx_in, ?_⟩
      have hpos_int : 0 < ∫ y in unitBall d, ‖x - y‖ ^ (α - (d : ℝ)) * h y := by
        have hnn : 0 ≤ ∫ y in unitBall d, ‖x - y‖ ^ (α - (d : ℝ)) * h y :=
          integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hh_nn y)
        rw [abs_of_nonneg hnn] at hxt
        exact lt_trans ht hxt
      have hint_x : IntegrableOn (fun y => ‖x - y‖ ^ (α - (d : ℝ)) * h y) (unitBall d) volume := by
        by_contra hnot
        rw [integral_undef hnot] at hpos_int
        exact lt_irrefl _ hpos_int
      have hlint_eq : ENNReal.ofReal (∫ y in unitBall d, ‖x - y‖ ^ (α - (d : ℝ)) * h y) =
          ∫⁻ y in unitBall d, ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y) :=
        ofReal_integral_eq_lintegral_ofReal hint_x
          (ae_of_all _ fun y => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (hh_nn y))
      have hsplit : (∫⁻ y in unitBall d, ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y)) =
          F x + ∫⁻ y in unitBall d \ ball x R, ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y) := by
        have hpt : ∀ y : Point d, ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y) =
            (ball x R).indicator (fun y => ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y)) y +
            (ball x R)ᶜ.indicator (fun y => ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y)) y := fun y => by
          by_cases hy : y ∈ ball x R <;> simp [hy]
        have hm_ind : AEMeasurable
            ((ball x R).indicator (fun y => ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y)))
            (volume.restrict (unitBall d)) :=
          (hint_x.aestronglyMeasurable.aemeasurable.ennreal_ofReal).indicator isOpen_ball.measurableSet
        have hm_indc : AEMeasurable
            ((ball x R)ᶜ.indicator (fun y => ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y)))
            (volume.restrict (unitBall d)) :=
          (hint_x.aestronglyMeasurable.aemeasurable.ennreal_ofReal).indicator isOpen_ball.measurableSet.compl
        calc (∫⁻ y in unitBall d, ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y))
            = (∫⁻ y in unitBall d,
                (ball x R).indicator (fun y => ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y)) y +
                (ball x R)ᶜ.indicator (fun y => ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y)) y) := by
              refine setLIntegral_congr_fun (measurableSet_unitBall d) fun y _ => hpt y
          _ = F x + ∫⁻ y in unitBall d,
                (ball x R)ᶜ.indicator (fun y => ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y)) y :=
              lintegral_add_left' hm_ind _
          _ = F x + ∫⁻ y in unitBall d \ ball x R, ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y) := by
              rw [lintegral_indicator isOpen_ball.measurableSet.compl,
                Measure.restrict_restrict isOpen_ball.measurableSet.compl, inter_comm]
              rfl
      have hfar_le : (∫⁻ y in unitBall d \ ball x R, ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y)) ≤
          ENNReal.ofReal (t / 2) := by
        have hpt_far : ∀ y ∈ unitBall d \ ball x R,
            ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y) ≤ ENNReal.ofReal (t / (2 * A)) * ENNReal.ofReal (h y) := by
          intro y hy
          have hge : R ≤ ‖x - y‖ := by
            have h2 := hy.2
            simp only [mem_ball, dist_eq_norm, norm_sub_rev, not_lt] at h2
            exact h2
          rw [← ENNReal.ofReal_mul (div_nonneg ht.le (by linarith))]
          apply ENNReal.ofReal_le_ofReal
          refine mul_le_mul_of_nonneg_right ?_ (hh_nn y)
          calc ‖x - y‖ ^ (α - (d : ℝ)) ≤ R ^ (α - (d : ℝ)) :=
                Real.rpow_le_rpow_of_nonpos hR_pos hge (by linarith)
            _ = t / (2 * A) := hR_far
        calc (∫⁻ y in unitBall d \ ball x R, ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y))
            ≤ ∫⁻ y in unitBall d \ ball x R, ENNReal.ofReal (t / (2 * A)) * ENNReal.ofReal (h y) :=
              setLIntegral_mono_ae ((hh_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal.mono_measure
                (Measure.restrict_mono sdiff_subset le_rfl)).const_mul _)
                (ae_of_all _ fun y hy => hpt_far y hy)
          _ ≤ ∫⁻ y in unitBall d, ENNReal.ofReal (t / (2 * A)) * ENNReal.ofReal (h y) :=
              lintegral_mono_set sdiff_subset
          _ = ENNReal.ofReal (t / (2 * A)) * ∫⁻ y in unitBall d, ENNReal.ofReal (h y) :=
              lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
          _ = ENNReal.ofReal (t / (2 * A)) * ENNReal.ofReal A := by
              rw [← ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh_nn)]
          _ = ENNReal.ofReal (t / 2) := by
              rw [← ENNReal.ofReal_mul (div_nonneg ht.le (by linarith))]
              congr 1; field_simp [hA_pos.ne']
      have ht_le : ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) ≤ F x + ENNReal.ofReal (t / 2) := by
        calc ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2)
            = ENNReal.ofReal t := by rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
          _ ≤ ENNReal.ofReal (∫ y in unitBall d, ‖x - y‖ ^ (α - (d : ℝ)) * h y) := by
              apply ENNReal.ofReal_le_ofReal
              rw [abs_of_nonneg hpos_int.le] at hxt
              exact hxt.le
          _ = ∫⁻ y in unitBall d, ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y) := hlint_eq
          _ = F x + ∫⁻ y in unitBall d \ ball x R, ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y) := hsplit
          _ ≤ F x + ENNReal.ofReal (t / 2) := add_le_add le_rfl hfar_le
      exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp ht_le
    -- Markov + Tonelli on `F`
    have hvol_le : ENNReal.ofReal (t / 2) * volume {x : Point d | x ∈ innerBall d ∧
        t < |∫ y in unitBall d, ‖x - y‖ ^ (α - (d : ℝ)) * h y|} ≤
        ENNReal.ofReal (cα * A * R ^ α) := by
      have hmarkov : ENNReal.ofReal (t / 2) * volume {x : Point d | x ∈ innerBall d ∧
          t < |∫ y in unitBall d, ‖x - y‖ ^ (α - (d : ℝ)) * h y|} ≤
          ∫⁻ x in innerBall d, F x := by
        calc ENNReal.ofReal (t / 2) * volume {x : Point d | x ∈ innerBall d ∧
              t < |∫ y in unitBall d, ‖x - y‖ ^ (α - (d : ℝ)) * h y|}
            ≤ ENNReal.ofReal (t / 2) * volume {x : Point d | x ∈ innerBall d ∧ ENNReal.ofReal (t / 2) ≤ F x} :=
              mul_le_mul_of_nonneg_left (measure_mono hE_sub) bot_le
          _ = ENNReal.ofReal (t / 2) * (volume.restrict (innerBall d)) {x : Point d | ENNReal.ofReal (t / 2) ≤ F x} := by
              rw [Measure.restrict_apply' (measurableSet_innerBall d)]
              congr 2; ext x; simp [and_comm]
          _ ≤ ∫⁻ x in innerBall d, F x := mul_meas_ge_le_lintegral₀ hF_meas _
      refine hmarkov.trans ?_
      let μ1 : Measure (Point d) := volume.restrict (innerBall d)
      let μ2 : Measure (Point d) := volume.restrict (unitBall d)
      have hton : (∫⁻ x in innerBall d, F x) =
          ∫⁻ y in unitBall d, ∫⁻ x in innerBall d,
            (ball x R).indicator (fun y => ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y)) y := by
        change (∫⁻ x, ∫⁻ y, (ball x R).indicator (fun y => ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y)) y ∂μ2 ∂μ1) = _
        rw [← lintegral_prod _ hprod_meas, lintegral_prod_symm _ hprod_meas]
      rw [hton]
      have hinner_ball : ∀ y : Point d,
          (∫⁻ x in innerBall d, (ball x R).indicator (fun y => ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y)) y) ≤
            ENNReal.ofReal (h y) * ENNReal.ofReal (R ^ α * I1) := fun y => by
        have hrew : (∫⁻ x in innerBall d,
              (ball x R).indicator (fun y => ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y)) y) =
            ENNReal.ofReal (h y) * ∫⁻ x in innerBall d,
              (ball y R).indicator (fun x => ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)))) x := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun (measurableSet_innerBall d) fun x _ => ?_
          by_cases hx : x ∈ ball y R
          · have hy' : y ∈ ball x R := by simpa [mem_ball, dist_comm] using hx
            simp [hx, hy', ENNReal.ofReal_mul (hh_nn y), mul_comm]
          · have hy' : y ∉ ball x R := by simpa [mem_ball, dist_comm] using hx
            simp [hx, hy']
        rw [hrew]
        refine mul_le_mul_of_nonneg_left ?_ bot_le
        have hball_eq : (∫⁻ z in ball (0 : Point d) R, ENNReal.ofReal (‖z‖ ^ (α - (d : ℝ)))) =
            ENNReal.ofReal (R ^ α * I1) := by
          rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_norm_rpow_ball (by omega) hα hR_pos)
            (ae_of_all _ fun z => Real.rpow_nonneg (norm_nonneg z) _),
            integral_norm_rpow_ball_scale hR_pos]
        rw [← hball_eq]
        calc (∫⁻ x in innerBall d, (ball y R).indicator (fun x => ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)))) x)
            ≤ ∫⁻ x : Point d, (ball y R).indicator (fun x => ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)))) x :=
              setLIntegral_le_lintegral _ _
          _ = ∫⁻ x in ball y R, ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ))) :=
              lintegral_indicator isOpen_ball.measurableSet _
          _ = ∫⁻ z in ball (0 : Point d) R, ENNReal.ofReal (‖z‖ ^ (α - (d : ℝ))) := by
              have hmp : MeasurePreserving (fun x : Point d => x - y) volume volume :=
                measurePreserving_sub_right volume y
              have hpre : (fun x : Point d => x - y) ⁻¹' ball (0 : Point d) R = ball y R := by
                ext x; simp [mem_ball, dist_eq_norm]
              rw [← hpre]
              exact hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.subRight y).measurableEmbedding
                (fun z => ENNReal.ofReal (‖z‖ ^ (α - (d : ℝ)))) (ball (0 : Point d) R)
      calc (∫⁻ y in unitBall d, ∫⁻ x in innerBall d,
              (ball x R).indicator (fun y => ENNReal.ofReal (‖x - y‖ ^ (α - (d : ℝ)) * h y)) y)
          ≤ ∫⁻ y in unitBall d, ENNReal.ofReal (h y) * ENNReal.ofReal (R ^ α * I1) :=
            setLIntegral_mono_ae ((hh_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal).mul_const _)
              (ae_of_all _ fun y _ => hinner_ball y)
        _ = (∫⁻ y in unitBall d, ENNReal.ofReal (h y)) * ENNReal.ofReal (R ^ α * I1) :=
            lintegral_mul_const'' _ hh_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        _ = ENNReal.ofReal (I1 * A * R ^ α) := by
            rw [← ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh_nn),
              ← ENNReal.ofReal_mul hA_nn]
            congr 1; ring
        _ ≤ ENNReal.ofReal (cα * A * R ^ α) := by
            apply ENNReal.ofReal_le_ofReal
            have : I1 ≤ cα := by linarith
            nlinarith [mul_nonneg hA_nn (Real.rpow_nonneg hR_pos.le α)]
    -- Solve for `volume E`, raise to `(d - α) / d`, and multiply by `ENNReal.ofReal t`
    set E : Set (Point d) := {x : Point d | x ∈ innerBall d ∧
      t < |∫ y in unitBall d, ‖x - y‖ ^ (α - (d : ℝ)) * h y|}
    have hE_le : volume E ≤ ENNReal.ofReal (2 * cα * A * R ^ α / t) := by
      have ht2_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (t / 2) := ENNReal.ofReal_pos.mpr (half_pos ht)
      rw [← ENNReal.mul_le_mul_iff_right ht2_pos.ne' ENNReal.ofReal_ne_top]
      calc ENNReal.ofReal (t / 2) * volume E
          ≤ ENNReal.ofReal (cα * A * R ^ α) := hvol_le
        _ = ENNReal.ofReal (t / 2) * ENNReal.ofReal (2 * cα * A * R ^ α / t) := by
            rw [← ENNReal.ofReal_mul (half_pos ht).le]
            congr 1; field_simp [ht.ne']
    have halg : t * (2 * cα * A * R ^ α / t) ^ (((d : ℝ) - α) / (d : ℝ)) = C * A := by
      have hinner : 2 * cα * A * R ^ α / t =
          (2 * cα * (2 : ℝ) ^ (α / ((d : ℝ) - α))) * (A / t) ^ ((d : ℝ) / ((d : ℝ) - α)) := by
        rw [hR_near, show 2 * A / t = 2 * (A / t) by ring,
          Real.mul_rpow (by norm_num) (div_nonneg hA_pos.le ht.le)]
        have hAt : (A / t) * (A / t) ^ (α / ((d : ℝ) - α)) = (A / t) ^ ((d : ℝ) / ((d : ℝ) - α)) := by
          rw [mul_comm, ← Real.rpow_add_one (div_pos hA_pos ht).ne']
          congr 1; field_simp [hda.ne']; ring
        calc 2 * cα * A * ((2 : ℝ) ^ (α / ((d : ℝ) - α)) * (A / t) ^ (α / ((d : ℝ) - α))) / t
            = (2 * cα * (2 : ℝ) ^ (α / ((d : ℝ) - α))) * ((A / t) * (A / t) ^ (α / ((d : ℝ) - α))) := by ring
          _ = (2 * cα * (2 : ℝ) ^ (α / ((d : ℝ) - α))) * (A / t) ^ ((d : ℝ) / ((d : ℝ) - α)) := by rw [hAt]
      rw [hinner, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (div_nonneg hA_pos.le ht.le),
        show (d : ℝ) / ((d : ℝ) - α) * (((d : ℝ) - α) / (d : ℝ)) = 1 by field_simp [hda.ne', hd_pos.ne'],
        Real.rpow_one]
      dsimp [C]; field_simp [ht.ne']
    calc ENNReal.ofReal t * (volume E) ^ (((d : ℝ) - α) / (d : ℝ))
        ≤ ENNReal.ofReal t * (ENNReal.ofReal (2 * cα * A * R ^ α / t)) ^ (((d : ℝ) - α) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left (ENNReal.rpow_le_rpow hE_le (div_nonneg hda.le hd_pos.le)) bot_le
      _ = ENNReal.ofReal (t * (2 * cα * A * R ^ α / t) ^ (((d : ℝ) - α) / (d : ℝ))) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (div_nonneg hda.le hd_pos.le),
            ← ENNReal.ofReal_mul ht.le]
      _ = ENNReal.ofReal (C * A) := by rw [halg]

/-- 2D exponential integrability bound via Jensen's inequality and Tonelli. -/
private lemma exp_integrable_d2 :
    ∃ Cexp : ℝ, 0 < Cexp ∧ ∀ C : ℝ, Cexp ≤ C →
      ∀ (u f : Point 2 → ℝ) (g : Point 2 → Point 2),
        dirichletSolution u f g → 0 < forcingNorm f →
        (∫⁻ x in innerBall 2, ENNReal.ofReal (Real.exp (|u x| / (C * forcingNorm f)))) ≤
          ENNReal.ofReal C := by
  set Ihalf : ℝ := ∫ z in ball (0 : Point 2) 2, Real.sqrt 2 * ‖z‖ ^ (-(1 / 2 : ℝ))
  have hIhalf_nn : 0 ≤ Ihalf := integral_nonneg fun z => mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _)
  set Cexp : ℝ := max (4 * cConst 2) Ihalf + 1
  have hCexp_pos : 0 < Cexp := by
    have := cConst_pos (show 2 ≤ 2 by norm_num)
    linarith [le_max_left (4 * cConst 2) Ihalf]
  refine ⟨Cexp, hCexp_pos, fun C hC u f g hsol hA => ?_⟩
  have hC_pos : 0 < C := lt_of_lt_of_le hCexp_pos hC
  have hC_ge4 : 4 * cConst 2 ≤ C := le_trans (by linarith [le_max_left (4 * cConst 2) Ihalf]) hC
  have hC_geI : Ihalf ≤ C := le_trans (by linarith [le_max_right (4 * cConst 2) Ihalf]) hC
  set A : ℝ := forcingNorm f
  have hf_int : IntegrableOn f (unitBall 2) volume := hsol.2.1
  have hu_repr := green_repr_u (show 2 ≤ 2 by norm_num) hsol
  -- Probability measure `μf` with density `|f| / A` on `unitBall 2`
  let w : Point 2 → ℝ := fun y => |f y| / A
  have hw_nn : ∀ y, 0 ≤ w y := fun y => div_nonneg (abs_nonneg _) hA.le
  have hw_int : IntegrableOn w (unitBall 2) volume := hf_int.abs.div_const A
  let μf : Measure (Point 2) := (volume.restrict (unitBall 2)).withDensity (fun y => ENNReal.ofReal (w y))
  have : IsProbabilityMeasure μf := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hw_int (ae_of_all _ hw_nn)]
    have h1 : (∫ y in unitBall 2, w y) = 1 := by
      dsimp [w]; rw [integral_div]; exact div_self hA.ne'
    rw [h1, ENNReal.ofReal_one]⟩
  -- Product integrability of `Real.sqrt 2 * ‖x - y‖ ^ (-1/2) * |f y|`
  have hK_int : IntegrableOn (fun z : Point 2 => Real.sqrt 2 * ‖z‖ ^ (-(1 / 2 : ℝ)))
      (ball (0 : Point 2) 2) volume := by
    have h1 := integrableOn_norm_rpow_ball (d := 2) (α := 3 / 2) (R := 2) (by norm_num) (by norm_num) (by norm_num)
    have heq : (fun z : Point 2 => ‖z‖ ^ ((3 / 2 : ℝ) - (2 : ℕ))) = fun z => ‖z‖ ^ (-(1 / 2 : ℝ)) := by
      ext z; norm_num
    rw [heq] at h1
    exact h1.const_mul (Real.sqrt 2)
  have hprod_int : Integrable (fun p : Point 2 × Point 2 =>
      (Real.sqrt 2 * ‖p.1 - p.2‖ ^ (-(1 / 2 : ℝ))) * |f p.2|)
      ((volume.restrict (innerBall 2)).prod (volume.restrict (unitBall 2))) :=
    integrable_prod_kernel_mul (measurable_const.mul (continuous_norm.measurable.pow_const _))
      (fun z => mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _)) hK_int hf_int
  have hae_fin : ∀ᵐ x ∂(volume.restrict (innerBall 2)),
      IntegrableOn (fun y => (Real.sqrt 2 * ‖x - y‖ ^ (-(1 / 2 : ℝ))) * |f y|) (unitBall 2) volume :=
    hprod_int.prod_right_ae
  -- Pointwise Jensen bound for a.e. `x ∈ innerBall 2`
  have hae_jensen : ∀ᵐ x ∂(volume.restrict (innerBall 2)),
      Real.exp (|u x| / (C * A)) ≤
        (1 / A) * ∫ y in unitBall 2, (Real.sqrt 2 * ‖x - y‖ ^ (-(1 / 2 : ℝ))) * |f y| := by
    have hae_ne : ∀ᵐ x ∂(volume.restrict (innerBall 2)), ∀ᵐ y ∂(volume.restrict (unitBall 2)), x ≠ y := by
      refine ae_of_all _ fun x => ?_
      rw [ae_iff]
      refine measure_mono_null (t := {x}) (fun y hy => by simpa using hy) ?_
      have : Nontrivial (Point 2) := nontrivial_point (by norm_num)
      exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by rw [measure_singleton])) bot_le
    filter_upwards [hu_repr, hae_fin, hae_ne, ae_restrict_mem (measurableSet_innerBall 2)] with x hux hfx hne hx
    let φ : Point 2 → ℝ := fun y => (1 / 2 : ℝ) * Real.log (2 / ‖x - y‖)
    have hφ_le_exp : ∀ y ∈ unitBall 2, x ≠ y →
        0 ≤ φ y ∧ Real.exp (φ y) = Real.sqrt 2 * ‖x - y‖ ^ (-(1 / 2 : ℝ)) ∧
          φ y ≤ Real.sqrt 2 * ‖x - y‖ ^ (-(1 / 2 : ℝ)) := fun y hy hxy => by
      have hx_lt : ‖x‖ < 1 / 2 := by simpa [innerBall, mem_ball] using hx
      have hy_lt : ‖y‖ < 1 := by simpa [unitBall, mem_ball] using hy
      have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hxy_lt2 : ‖x - y‖ < 2 := lt_of_le_of_lt (norm_sub_le x y) (by linarith)
      have hge1 : 1 ≤ 2 / ‖x - y‖ := (one_le_div hxy_pos).mpr hxy_lt2.le
      have hnn : 0 ≤ φ y := mul_nonneg (by norm_num) (Real.log_nonneg hge1)
      have hexp : Real.exp (φ y) = Real.sqrt 2 * ‖x - y‖ ^ (-(1 / 2 : ℝ)) := by
        dsimp [φ]
        rw [mul_comm, ← Real.rpow_def_of_pos (div_pos (by norm_num) hxy_pos),
          Real.div_rpow (by norm_num) hxy_pos.le, Real.sqrt_eq_rpow, div_eq_mul_inv,
          ← Real.rpow_neg hxy_pos.le]
      have hle : φ y ≤ Real.sqrt 2 * ‖x - y‖ ^ (-(1 / 2 : ℝ)) := by
        rw [← hexp]; linarith [Real.add_one_le_exp (φ y)]
      exact ⟨hnn, hexp, hle⟩
    have hgreen_le : ∀ y ∈ unitBall 2, x ≠ y →
        |greenSing 2 x y| / C ≤ φ y := fun y hy hxy => by
      have hy_lt : ‖y‖ < 1 := by simpa [unitBall, mem_ball] using hy
      have hxy_pos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
      have hQ := refQ_bounds hx hy_lt.le
      have hG_eq : greenSing 2 x y = cConst 2 * Real.log (refQ x y / ‖x - y‖ ^ 2) := by
        simp only [greenSing, phiSing, refHSing, ↓reduceIte]
        rw [Real.log_div (by linarith [hQ.1]) (sq_pos_of_pos hxy_pos).ne']; ring
      have hc2 := cConst_pos (show 2 ≤ 2 by norm_num)
      have hG_nn : 0 ≤ greenSing 2 x y := by
        rw [hG_eq]
        exact mul_nonneg hc2.le (Real.log_nonneg ((one_le_div (sq_pos_of_pos hxy_pos)).mpr hQ.2.2))
      rw [abs_of_nonneg hG_nn, hG_eq]
      have hlog_le : Real.log (refQ x y / ‖x - y‖ ^ 2) ≤ 2 * Real.log (2 / ‖x - y‖) := by
        calc Real.log (refQ x y / ‖x - y‖ ^ 2)
            ≤ Real.log (4 / ‖x - y‖ ^ 2) :=
              Real.log_le_log (div_pos (by linarith [hQ.1]) (sq_pos_of_pos hxy_pos))
                (div_le_div_of_nonneg_right hQ.2.1 (sq_nonneg _))
          _ = Real.log ((2 / ‖x - y‖) ^ 2) := by congr 1; ring
          _ = 2 * Real.log (2 / ‖x - y‖) := by rw [Real.log_pow]; push_cast; ring
      have hlog_nn : 0 ≤ Real.log (2 / ‖x - y‖) := by
        have hx_lt : ‖x‖ < 1 / 2 := by simpa [innerBall, mem_ball] using hx
        have hxy_lt2 : ‖x - y‖ ≤ 2 := (norm_sub_le x y).trans (by linarith)
        exact Real.log_nonneg ((one_le_div hxy_pos).mpr hxy_lt2)
      rw [div_le_iff₀ hC_pos]
      calc cConst 2 * Real.log (refQ x y / ‖x - y‖ ^ 2)
          ≤ cConst 2 * (2 * Real.log (2 / ‖x - y‖)) := mul_le_mul_of_nonneg_left hlog_le hc2.le
        _ = (2 * cConst 2) * Real.log (2 / ‖x - y‖) := by ring
        _ ≤ (1 / 2 * C) * Real.log (2 / ‖x - y‖) :=
            mul_le_mul_of_nonneg_right (by linarith) hlog_nn
        _ = φ y * C := by dsimp [φ]; ring
    have hφ_int_μf : Integrable φ μf := by
      have h1 : Integrable (fun y => w y * φ y) (volume.restrict (unitBall 2)) := by
        refine (hfx.div_const A).mono'
          (hw_int.aestronglyMeasurable.mul
            (measurable_const.mul (Real.measurable_log.comp (measurable_const.div
              (continuous_const.sub continuous_id).norm.measurable))).aestronglyMeasurable) ?_
        filter_upwards [hne, ae_restrict_mem (measurableSet_unitBall 2)] with y hxy hy
        have h3 := hφ_le_exp y hy hxy
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw_nn y), abs_of_nonneg h3.1]
        dsimp [w]
        calc |f y| / A * φ y ≤ |f y| / A * (Real.sqrt 2 * ‖x - y‖ ^ (-(1 / 2 : ℝ))) :=
              mul_le_mul_of_nonneg_left h3.2.2 (div_nonneg (abs_nonneg _) hA.le)
          _ = Real.sqrt 2 * ‖x - y‖ ^ (-(1 / 2 : ℝ)) * |f y| / A := by ring
      rw [integrable_withDensity_iff_integrable_smul₀' hw_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      exact h1.congr (ae_of_all _ fun y => by dsimp only; rw [ENNReal.toReal_ofReal (hw_nn y), smul_eq_mul])
    have hexp_int_μf : Integrable (fun y => Real.exp (φ y)) μf := by
      have h1 : Integrable (fun y => w y * Real.exp (φ y)) (volume.restrict (unitBall 2)) := by
        refine (hfx.div_const A).congr ?_
        filter_upwards [hne, ae_restrict_mem (measurableSet_unitBall 2)] with y hxy hy
        rw [(hφ_le_exp y hy hxy).2.1]; dsimp [w]; ring
      rw [integrable_withDensity_iff_integrable_smul₀' hw_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      exact h1.congr (ae_of_all _ fun y => by dsimp only; rw [ENNReal.toReal_ofReal (hw_nn y), smul_eq_mul])
    have hu_le_int : |u x| / (C * A) ≤ ∫ y, φ y ∂μf := by
      rw [integral_withDensity_eq_integral_toReal_smul₀ hw_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      have heq_μf : (∫ y in unitBall 2, (ENNReal.ofReal (w y)).toReal • φ y) =
          ∫ y in unitBall 2, φ y * (|f y| / A) := by
        refine setIntegral_congr_fun (measurableSet_unitBall 2) fun y _ => ?_
        rw [ENNReal.toReal_ofReal (hw_nn y), smul_eq_mul, mul_comm]
      rw [heq_μf, hux, abs_neg]
      have hG_int_x : IntegrableOn (fun y => greenSing 2 x y * f y) (unitBall 2) volume := by
        have hdom_x : IntegrableOn (fun y => |f y| * (C * φ y)) (unitBall 2) volume := by
          have h1 := ((integrable_withDensity_iff_integrable_smul₀' hw_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hφ_int_μf).const_mul (C * A)
          refine h1.congr (ae_of_all _ fun y => ?_)
          dsimp only; rw [ENNReal.toReal_ofReal (hw_nn y), smul_eq_mul]; dsimp only [w]; field_simp [hA.ne']
        refine hdom_x.mono'
          (((measurable_greenSing 2).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
            hf_int.aestronglyMeasurable) ?_
        filter_upwards [hne, ae_restrict_mem (measurableSet_unitBall 2)] with y hxy hy
        rw [Real.norm_eq_abs, abs_mul, mul_comm |greenSing 2 x y|]
        have hle := (div_le_iff₀ hC_pos).mp (hgreen_le y hy hxy)
        calc |f y| * |greenSing 2 x y| ≤ |f y| * (φ y * C) := mul_le_mul_of_nonneg_left hle (abs_nonneg _)
          _ = |f y| * (C * φ y) := by ring
      calc |∫ y in unitBall 2, greenSing 2 x y * f y| / (C * A)
          ≤ (∫ y in unitBall 2, |greenSing 2 x y * f y|) / (C * A) :=
            div_le_div_of_nonneg_right abs_integral_le_integral_abs (by positivity)
        _ = ∫ y in unitBall 2, (|greenSing 2 x y| / C) * (|f y| / A) := by
            rw [← integral_div]
            refine setIntegral_congr_fun (measurableSet_unitBall 2) fun y _ => by rw [abs_mul]; ring
        _ ≤ ∫ y in unitBall 2, φ y * (|f y| / A) := by
            refine integral_mono_ae ((hG_int_x.abs.div_const (C * A)).congr (ae_of_all _ fun y => by dsimp only; rw [abs_mul]; ring))
              (by
                have h1 := (integrable_withDensity_iff_integrable_smul₀'
                  hw_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
                  (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hφ_int_μf
                exact h1.congr (ae_of_all _ fun y => by
                  dsimp only [w]; rw [ENNReal.toReal_ofReal (hw_nn y), smul_eq_mul, mul_comm])) ?_
            filter_upwards [hne, ae_restrict_mem (measurableSet_unitBall 2)] with y hxy hy
            exact mul_le_mul_of_nonneg_right (hgreen_le y hy hxy) (div_nonneg (abs_nonneg _) hA.le)
    calc Real.exp (|u x| / (C * A))
        ≤ Real.exp (∫ y, φ y ∂μf) := Real.exp_le_exp.mpr hu_le_int
      _ ≤ ∫ y, Real.exp (φ y) ∂μf :=
          convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
            (ae_of_all _ fun _ => trivial) hφ_int_μf hexp_int_μf
      _ = (1 / A) * ∫ y in unitBall 2, (Real.sqrt 2 * ‖x - y‖ ^ (-(1 / 2 : ℝ))) * |f y| := by
          rw [integral_withDensity_eq_integral_toReal_smul₀ hw_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
            (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [hne, ae_restrict_mem (measurableSet_unitBall 2)] with y hxy hy
          rw [ENNReal.toReal_ofReal (hw_nn y), smul_eq_mul, (hφ_le_exp y hy hxy).2.1]
          dsimp [w]; ring
  -- Integrate over `x ∈ innerBall 2` via Tonelli
  have hlint_le : (∫⁻ x in innerBall 2, ENNReal.ofReal (Real.exp (|u x| / (C * A)))) ≤
      ENNReal.ofReal Ihalf := by
    calc (∫⁻ x in innerBall 2, ENNReal.ofReal (Real.exp (|u x| / (C * A))))
        ≤ ∫⁻ x in innerBall 2,
            ENNReal.ofReal ((1 / A) * ∫ y in unitBall 2, (Real.sqrt 2 * ‖x - y‖ ^ (-(1 / 2 : ℝ))) * |f y|) :=
          lintegral_mono_ae (hae_jensen.mono fun x hx => ENNReal.ofReal_le_ofReal hx)
      _ = ENNReal.ofReal (1 / A) *
            ∫⁻ x in innerBall 2, ENNReal.ofReal (∫ y in unitBall 2, (Real.sqrt 2 * ‖x - y‖ ^ (-(1 / 2 : ℝ))) * |f y|) := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          refine setLIntegral_congr_fun (measurableSet_innerBall 2) fun x _ => ?_
          rw [ENNReal.ofReal_mul (div_nonneg zero_le_one hA.le)]
      _ = ENNReal.ofReal (1 / A) *
            ∫⁻ x in innerBall 2, ∫⁻ y in unitBall 2,
              ENNReal.ofReal ((Real.sqrt 2 * ‖x - y‖ ^ (-(1 / 2 : ℝ))) * |f y|) := by
          congr 1
          refine lintegral_congr_ae (hae_fin.mono fun x hfx => ?_)
          exact ofReal_integral_eq_lintegral_ofReal hfx
            (ae_of_all _ fun y => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))
              (abs_nonneg _))
      _ ≤ ENNReal.ofReal (1 / A) * (ENNReal.ofReal A * ENNReal.ofReal Ihalf) := by
          refine mul_le_mul_of_nonneg_left ?_ bot_le
          let μ1 : Measure (Point 2) := volume.restrict (innerBall 2)
          let μ2 : Measure (Point 2) := volume.restrict (unitBall 2)
          have hmeas_p : AEMeasurable (fun p : Point 2 × Point 2 =>
              ENNReal.ofReal ((Real.sqrt 2 * ‖p.1 - p.2‖ ^ (-(1 / 2 : ℝ))) * |f p.2|)) (μ1.prod μ2) :=
            hprod_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
          have hton : (∫⁻ x in innerBall 2, ∫⁻ y in unitBall 2,
                ENNReal.ofReal ((Real.sqrt 2 * ‖x - y‖ ^ (-(1 / 2 : ℝ))) * |f y|)) =
              ∫⁻ y in unitBall 2, ∫⁻ x in innerBall 2,
                ENNReal.ofReal ((Real.sqrt 2 * ‖x - y‖ ^ (-(1 / 2 : ℝ))) * |f y|) := by
            change (∫⁻ x, ∫⁻ y, ENNReal.ofReal ((Real.sqrt 2 * ‖x - y‖ ^ (-(1 / 2 : ℝ))) * |f y|) ∂μ2 ∂μ1) = _
            rw [← lintegral_prod _ hmeas_p, lintegral_prod_symm _ hmeas_p]
          rw [hton]
          have hI_eq : (∫⁻ z in ball (0 : Point 2) 2, ENNReal.ofReal (Real.sqrt 2 * ‖z‖ ^ (-(1 / 2 : ℝ)))) =
              ENNReal.ofReal Ihalf :=
            (ofReal_integral_eq_lintegral_ofReal hK_int
              (ae_of_all _ fun z => mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (norm_nonneg z) _))).symm
          calc (∫⁻ y in unitBall 2, ∫⁻ x in innerBall 2,
                  ENNReal.ofReal ((Real.sqrt 2 * ‖x - y‖ ^ (-(1 / 2 : ℝ))) * |f y|))
              ≤ ∫⁻ y in unitBall 2, ENNReal.ofReal |f y| * ENNReal.ofReal Ihalf := by
                refine setLIntegral_mono_ae ((hf_int.abs.aestronglyMeasurable.aemeasurable.ennreal_ofReal).mul_const _)
                  (ae_of_all _ fun y hy => ?_)
                have hpull : (∫⁻ x in innerBall 2,
                      ENNReal.ofReal ((Real.sqrt 2 * ‖x - y‖ ^ (-(1 / 2 : ℝ))) * |f y|)) =
                    ENNReal.ofReal |f y| * ∫⁻ x in innerBall 2,
                      ENNReal.ofReal (Real.sqrt 2 * ‖x - y‖ ^ (-(1 / 2 : ℝ))) := by
                  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
                  refine setLIntegral_congr_fun (measurableSet_innerBall 2) fun x _ => ?_
                  rw [mul_comm, ENNReal.ofReal_mul (abs_nonneg _)]
                rw [hpull, ← hI_eq]
                refine mul_le_mul_of_nonneg_left ?_ bot_le
                have hmp : MeasurePreserving (fun x : Point 2 => x - y) volume volume :=
                  measurePreserving_sub_right volume y
                have hpre : (fun x : Point 2 => x - y) ⁻¹' ((· - y) '' innerBall 2) = innerBall 2 := by
                  ext x; simp
                have htr : (∫⁻ x in innerBall 2, ENNReal.ofReal (Real.sqrt 2 * ‖x - y‖ ^ (-(1 / 2 : ℝ)))) =
                    ∫⁻ z in ((· - y) '' innerBall 2), ENNReal.ofReal (Real.sqrt 2 * ‖z‖ ^ (-(1 / 2 : ℝ))) := by
                  conv_lhs => rw [← hpre]
                  exact hmp.setLIntegral_comp_preimage_emb (MeasurableEquiv.subRight y).measurableEmbedding
                    (fun z => ENNReal.ofReal (Real.sqrt 2 * ‖z‖ ^ (-(1 / 2 : ℝ)))) ((· - y) '' innerBall 2)
                rw [htr]
                refine lintegral_mono_set fun z hz => ?_
                rcases hz with ⟨x, hx, rfl⟩
                have hx_lt : ‖x‖ < 1 / 2 := by simpa [innerBall, mem_ball] using hx
                have hy_lt : ‖y‖ < 1 := by simpa [unitBall, mem_ball] using hy
                simp only [mem_ball, dist_zero_right]
                exact lt_of_le_of_lt (norm_sub_le x y) (by linarith)
            _ = (∫⁻ y in unitBall 2, ENNReal.ofReal |f y|) * ENNReal.ofReal Ihalf :=
                lintegral_mul_const'' _ hf_int.abs.aestronglyMeasurable.aemeasurable.ennreal_ofReal
            _ = ENNReal.ofReal A * ENNReal.ofReal Ihalf := by
                have hA_eq : A = ∫ y in unitBall 2, |f y| := rfl
                rw [hA_eq, ofReal_integral_eq_lintegral_ofReal hf_int.abs (ae_of_all _ fun _ => abs_nonneg _)]
      _ = ENNReal.ofReal Ihalf := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg zero_le_one hA.le),
            one_div_mul_cancel hA.ne', ENNReal.ofReal_one, one_mul]
  exact hlint_le.trans (ENNReal.ofReal_le_ofReal hC_geI)

/-- Full proof of `OMA.S_mo_369940.main`. -/
private lemma main_proof :
    (∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 < C ∧
      ∀ (u f : Point d → ℝ) (g : Point d → Point d), dirichletSolution u f g →
        (d = 1 → ∀ᵐ x ∂(volume.restrict (innerBall d)),
          |u x| + ‖g x‖ ≤ C * forcingNorm f) ∧
        (2 ≤ d →
          weakLpBound (innerBall d) (fun x => ‖g x‖) ((d : ℝ) / (d - 1 : ℝ))
            (C * forcingNorm f)) ∧
        (2 < d →
          weakLpBound (innerBall d) u ((d : ℝ) / (d - 2 : ℝ)) (C * forcingNorm f)) ∧
        (d = 2 → 0 < forcingNorm f →
          (∫⁻ x in innerBall d, ENNReal.ofReal
            (Real.exp (|u x| / (C * forcingNorm f)))) ≤ ENNReal.ofReal C)) ∧
    (∀ d : ℕ, 2 ≤ d → ∀ M : ℝ, 0 < M →
      ∃ (u f : Point d → ℝ) (g : Point d → Point d),
        testFunction u ∧ dirichletSolution u f g ∧
        ENNReal.ofReal (M * forcingNorm f) <
          eLpNorm g (ENNReal.ofReal ((d : ℝ) / (d - 1 : ℝ)))
            (volume.restrict (innerBall d))) := by
  constructor
  · intro d hd1
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      refine ⟨6, by norm_num, fun u f g hsol => ⟨fun _ => bound_d1 hsol,
        fun h => by omega, fun h => by omega, fun h => by omega⟩⟩
    · have hd2 : 2 ≤ d := by omega
      obtain ⟨Cr1, hCr1_pos, hCr1⟩ := weakLp_riesz hd2 (α := 1) zero_lt_one (by exact_mod_cast (show 1 < d by omega))
      set Cg : ℝ := (d : ℝ) * gradDomConst d * Cr1
      have hCg_pos : 0 < Cg := mul_pos (mul_pos (by positivity) (gradDomConst_pos hd2)) hCr1_pos
      by_cases hd_eq2 : d = 2
      · subst hd_eq2
        obtain ⟨Cexp, hCexp_pos, hCexp⟩ := exp_integrable_d2
        set C : ℝ := max Cg Cexp
        have hC_pos : 0 < C := lt_of_lt_of_le hCg_pos (le_max_left _ _)
        refine ⟨C, hC_pos, fun u f g hsol => ⟨fun h => by omega, fun _ => ?_, fun h => by omega, fun _ hA => ?_⟩⟩
        · have hf_abs : IntegrableOn (fun y => |f y|) (unitBall 2) volume := hsol.2.1.abs
          have hweak1 := weakLpBound_const_mul (mul_pos (by norm_num : (0 : ℝ) < (2 : ℕ)) (gradDomConst_pos hd2))
            (hCr1 (fun y => |f y|) hf_abs (fun _ => abs_nonneg _))
          have hae_g : ∀ᵐ x ∂(volume.restrict (innerBall 2)),
              |‖g x‖| ≤ |((2 : ℕ) : ℝ) * gradDomConst 2 *
                (∫ y in unitBall 2, ‖x - y‖ ^ ((1 : ℝ) - (2 : ℕ)) * |f y|)| := by
            have hall : ∀ᵐ x ∂(volume.restrict (innerBall 2)),
                ∀ i : Fin 2, g x i = -(∫ y in unitBall 2, gradXGreenSing 2 x y i * f y) :=
              ae_all_iff.mpr fun i => green_repr_g hd2 hsol i
            have hdom_g : Integrable (fun p : Point 2 × Point 2 =>
                (gradDomConst 2 * ‖p.1 - p.2‖ ^ (1 - (2 : ℕ) : ℝ)) * |f p.2|)
                ((volume.restrict (innerBall 2)).prod (volume.restrict (unitBall 2))) :=
              integrable_prod_kernel_mul (measurable_const.mul (continuous_norm.measurable.pow_const _))
                (fun z => mul_nonneg (gradDomConst_pos hd2).le (Real.rpow_nonneg (norm_nonneg z) _))
                ((integrableOn_norm_rpow_ball (d := 2) (α := 1) (R := 2) (by norm_num) zero_lt_one (by norm_num)).const_mul _)
                hsol.2.1
            have hae_ne : ∀ᵐ x ∂(volume.restrict (innerBall 2)), ∀ᵐ y ∂(volume.restrict (unitBall 2)), x ≠ y := by
              refine ae_of_all _ fun x => ?_
              rw [ae_iff]
              refine measure_mono_null (t := {x}) (fun y hy => by simpa using hy) ?_
              have : Nontrivial (Point 2) := nontrivial_point (by norm_num)
              exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by rw [measure_singleton])) bot_le
            filter_upwards [hall, hdom_g.prod_right_ae, hae_ne, ae_restrict_mem (measurableSet_innerBall 2)] with x hx hfx hne hxin
            have hcoord_le : ∀ i : Fin 2, |g x i| ≤
                gradDomConst 2 * ∫ y in unitBall 2, ‖x - y‖ ^ ((1 : ℝ) - (2 : ℕ)) * |f y| := fun i => by
              rw [hx i, abs_neg, ← integral_const_mul]
              have hgi_int : IntegrableOn (fun y => gradXGreenSing 2 x y i * f y) (unitBall 2) volume := by
                refine hfx.mono' (((measurable_gradXGreenSing 2 i).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
                  hsol.2.1.aestronglyMeasurable) ?_
                filter_upwards [hne, ae_restrict_mem (measurableSet_unitBall 2)] with y hxy hy
                rw [Real.norm_eq_abs, abs_mul]
                have hc : |gradXGreenSing 2 x y i| ≤ gradDomConst 2 * ‖x - y‖ ^ (1 - (2 : ℕ) : ℝ) := by
                  refine le_of_tendsto (tendsto_partialDeriv_x_greenEps i hxin hy hxy).abs ?_
                  filter_upwards [self_mem_nhdsWithin] with ε hε
                  exact abs_partialDeriv_x_greenEps_le hd2 hε i hxin hy hxy
                exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
              calc |∫ y in unitBall 2, gradXGreenSing 2 x y i * f y|
                  ≤ ∫ y in unitBall 2, |gradXGreenSing 2 x y i * f y| := abs_integral_le_integral_abs
                _ ≤ ∫ y in unitBall 2, gradDomConst 2 * (‖x - y‖ ^ ((1 : ℝ) - (2 : ℕ)) * |f y|) := by
                    refine integral_mono_ae hgi_int.abs (hfx.congr (ae_of_all _ fun y => by ring)) ?_
                    filter_upwards [hne, ae_restrict_mem (measurableSet_unitBall 2)] with y hxy hy
                    rw [abs_mul]
                    have hc : |gradXGreenSing 2 x y i| ≤ gradDomConst 2 * ‖x - y‖ ^ (1 - (2 : ℕ) : ℝ) := by
                      refine le_of_tendsto (tendsto_partialDeriv_x_greenEps i hxin hy hxy).abs ?_
                      filter_upwards [self_mem_nhdsWithin] with ε hε
                      exact abs_partialDeriv_x_greenEps_le hd2 hε i hxin hy hxy
                    calc |gradXGreenSing 2 x y i| * |f y|
                        ≤ (gradDomConst 2 * ‖x - y‖ ^ (1 - (2 : ℕ) : ℝ)) * |f y| :=
                          mul_le_mul_of_nonneg_right hc (abs_nonneg _)
                      _ = gradDomConst 2 * (‖x - y‖ ^ ((1 : ℝ) - (2 : ℕ)) * |f y|) := by ring
            have hnorm_sum : ‖g x‖ ≤ ∑ i : Fin 2, |g x i| := by
              calc ‖g x‖ = ‖∑ i : Fin 2, (g x i) • EuclideanSpace.single i (1 : ℝ)‖ := by
                    conv_lhs => rw [point_eq_sum_single (g x)]
                _ ≤ ∑ i : Fin 2, ‖(g x i) • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
                _ = ∑ i : Fin 2, |g x i| := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg
              (mul_nonneg (Nat.cast_nonneg 2) (gradDomConst_pos hd2).le)
              (integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)))]
            calc ‖g x‖ ≤ ∑ i : Fin 2, |g x i| := hnorm_sum
              _ ≤ ∑ _i : Fin 2, gradDomConst 2 * ∫ y in unitBall 2, ‖x - y‖ ^ ((1 : ℝ) - (2 : ℕ)) * |f y| :=
                  Finset.sum_le_sum fun i _ => hcoord_le i
              _ = ((2 : ℕ) : ℝ) * gradDomConst 2 * ∫ y in unitBall 2, ‖x - y‖ ^ ((1 : ℝ) - (2 : ℕ)) * |f y| := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          have hweak2 := weakLpBound_mono_ae (measurableSet_innerBall 2) (by norm_num) hae_g hweak1
          refine weakLpBound_mono_K hweak2 ?_
          have hA_nn : 0 ≤ forcingNorm f := integral_nonneg fun _ => abs_nonneg _
          calc (((2 : ℕ) : ℝ) * gradDomConst 2) * (Cr1 * forcingNorm f)
              = Cg * forcingNorm f := by dsimp [Cg]; ring
            _ ≤ C * forcingNorm f := mul_le_mul_of_nonneg_right (le_max_left _ _) hA_nn
        · exact hCexp C (le_max_right _ _) u f g hsol hA
      · have hd3 : 2 < d := by omega
        obtain ⟨Cr2, hCr2_pos, hCr2⟩ := weakLp_riesz hd2 (α := 2) (by norm_num) (by exact_mod_cast hd3)
        set Cu : ℝ := cConst d * Cr2
        have hCu_pos : 0 < Cu := mul_pos (cConst_pos hd2) hCr2_pos
        set C : ℝ := max Cg Cu
        have hC_pos : 0 < C := lt_of_lt_of_le hCg_pos (le_max_left _ _)
        refine ⟨C, hC_pos, fun u f g hsol => ⟨fun h => by omega, fun _ => ?_, fun _ => ?_, fun h => by omega⟩⟩
        · have hf_abs : IntegrableOn (fun y => |f y|) (unitBall d) volume := hsol.2.1.abs
          have hweak1 := weakLpBound_const_mul (mul_pos (by positivity : (0 : ℝ) < (d : ℝ)) (gradDomConst_pos hd2))
            (hCr1 (fun y => |f y|) hf_abs (fun _ => abs_nonneg _))
          have hae_g : ∀ᵐ x ∂(volume.restrict (innerBall d)),
              |‖g x‖| ≤ |(d : ℝ) * gradDomConst d *
                (∫ y in unitBall d, ‖x - y‖ ^ ((1 : ℝ) - (d : ℝ)) * |f y|)| := by
            have hall : ∀ᵐ x ∂(volume.restrict (innerBall d)),
                ∀ i : Fin d, g x i = -(∫ y in unitBall d, gradXGreenSing d x y i * f y) :=
              ae_all_iff.mpr fun i => green_repr_g hd2 hsol i
            have hdom_g : Integrable (fun p : Point d × Point d =>
                (gradDomConst d * ‖p.1 - p.2‖ ^ (1 - (d : ℝ))) * |f p.2|)
                ((volume.restrict (innerBall d)).prod (volume.restrict (unitBall d))) :=
              integrable_prod_kernel_mul (measurable_const.mul (continuous_norm.measurable.pow_const _))
                (fun z => mul_nonneg (gradDomConst_pos hd2).le (Real.rpow_nonneg (norm_nonneg z) _))
                ((integrableOn_norm_rpow_ball (d := d) (α := 1) (R := 2) (by omega) zero_lt_one (by norm_num)).const_mul _)
                hsol.2.1
            have hae_ne : ∀ᵐ x ∂(volume.restrict (innerBall d)), ∀ᵐ y ∂(volume.restrict (unitBall d)), x ≠ y := by
              refine ae_of_all _ fun x => ?_
              rw [ae_iff]
              refine measure_mono_null (t := {x}) (fun y hy => by simpa using hy) ?_
              have : Nontrivial (Point d) := nontrivial_point (by omega)
              exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by rw [measure_singleton])) bot_le
            filter_upwards [hall, hdom_g.prod_right_ae, hae_ne, ae_restrict_mem (measurableSet_innerBall d)] with x hx hfx hne hxin
            have hcoord_le : ∀ i : Fin d, |g x i| ≤
                gradDomConst d * ∫ y in unitBall d, ‖x - y‖ ^ ((1 : ℝ) - (d : ℝ)) * |f y| := fun i => by
              rw [hx i, abs_neg, ← integral_const_mul]
              have hgi_int : IntegrableOn (fun y => gradXGreenSing d x y i * f y) (unitBall d) volume := by
                refine hfx.mono' (((measurable_gradXGreenSing d i).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
                  hsol.2.1.aestronglyMeasurable) ?_
                filter_upwards [hne, ae_restrict_mem (measurableSet_unitBall d)] with y hxy hy
                rw [Real.norm_eq_abs, abs_mul]
                have hc : |gradXGreenSing d x y i| ≤ gradDomConst d * ‖x - y‖ ^ (1 - (d : ℝ)) := by
                  refine le_of_tendsto (tendsto_partialDeriv_x_greenEps i hxin hy hxy).abs ?_
                  filter_upwards [self_mem_nhdsWithin] with ε hε
                  exact abs_partialDeriv_x_greenEps_le hd2 hε i hxin hy hxy
                exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
              calc |∫ y in unitBall d, gradXGreenSing d x y i * f y|
                  ≤ ∫ y in unitBall d, |gradXGreenSing d x y i * f y| := abs_integral_le_integral_abs
                _ ≤ ∫ y in unitBall d, gradDomConst d * (‖x - y‖ ^ ((1 : ℝ) - (d : ℝ)) * |f y|) := by
                    refine integral_mono_ae hgi_int.abs (hfx.congr (ae_of_all _ fun y => by ring)) ?_
                    filter_upwards [hne, ae_restrict_mem (measurableSet_unitBall d)] with y hxy hy
                    rw [abs_mul]
                    have hc : |gradXGreenSing d x y i| ≤ gradDomConst d * ‖x - y‖ ^ (1 - (d : ℝ)) := by
                      refine le_of_tendsto (tendsto_partialDeriv_x_greenEps i hxin hy hxy).abs ?_
                      filter_upwards [self_mem_nhdsWithin] with ε hε
                      exact abs_partialDeriv_x_greenEps_le hd2 hε i hxin hy hxy
                    calc |gradXGreenSing d x y i| * |f y|
                        ≤ (gradDomConst d * ‖x - y‖ ^ (1 - (d : ℝ))) * |f y| :=
                          mul_le_mul_of_nonneg_right hc (abs_nonneg _)
                      _ = gradDomConst d * (‖x - y‖ ^ ((1 : ℝ) - (d : ℝ)) * |f y|) := by ring
            have hnorm_sum : ‖g x‖ ≤ ∑ i : Fin d, |g x i| := by
              calc ‖g x‖ = ‖∑ i : Fin d, (g x i) • EuclideanSpace.single i (1 : ℝ)‖ := by
                    conv_lhs => rw [point_eq_sum_single (g x)]
                _ ≤ ∑ i : Fin d, ‖(g x i) • EuclideanSpace.single i (1 : ℝ)‖ := norm_sum_le _ _
                _ = ∑ i : Fin d, |g x i| := by
                    refine Finset.sum_congr rfl fun i _ => ?_
                    rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one]
            rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg d) (gradDomConst_pos hd2).le)
              (integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _)))]
            calc ‖g x‖ ≤ ∑ i : Fin d, |g x i| := hnorm_sum
              _ ≤ ∑ _i : Fin d, gradDomConst d * ∫ y in unitBall d, ‖x - y‖ ^ ((1 : ℝ) - (d : ℝ)) * |f y| :=
                  Finset.sum_le_sum fun i _ => hcoord_le i
              _ = (d : ℝ) * gradDomConst d * ∫ y in unitBall d, ‖x - y‖ ^ ((1 : ℝ) - (d : ℝ)) * |f y| := by
                  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          have hp_pos : (0 : ℝ) < (d : ℝ) / ((d : ℝ) - 1) := by
            have hd2r : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
            exact div_pos (by linarith) (by linarith)
          have hweak2 := weakLpBound_mono_ae (measurableSet_innerBall d) hp_pos hae_g hweak1
          refine weakLpBound_mono_K hweak2 ?_
          have hA_nn : 0 ≤ forcingNorm f := integral_nonneg fun _ => abs_nonneg _
          calc ((d : ℝ) * gradDomConst d) * (Cr1 * forcingNorm f)
              = Cg * forcingNorm f := by dsimp [Cg]; ring
            _ ≤ C * forcingNorm f := mul_le_mul_of_nonneg_right (le_max_left _ _) hA_nn
        · have hf_abs : IntegrableOn (fun y => |f y|) (unitBall d) volume := hsol.2.1.abs
          have hweak1 := weakLpBound_const_mul (cConst_pos hd2)
            (hCr2 (fun y => |f y|) hf_abs (fun _ => abs_nonneg _))
          have hae_u : ∀ᵐ x ∂(volume.restrict (innerBall d)),
              |u x| ≤ |cConst d * (∫ y in unitBall d, ‖x - y‖ ^ ((2 : ℝ) - (d : ℝ)) * |f y|)| := by
            have hdom_u : Integrable (fun p : Point d × Point d =>
                (cConst d * ‖p.1 - p.2‖ ^ (2 - (d : ℝ))) * |f p.2|)
                ((volume.restrict (innerBall d)).prod (volume.restrict (unitBall d))) :=
              integrable_prod_kernel_mul (measurable_const.mul (continuous_norm.measurable.pow_const _))
                (fun z => mul_nonneg (cConst_pos hd2).le (Real.rpow_nonneg (norm_nonneg z) _))
                ((integrableOn_norm_rpow_ball (d := d) (α := 2) (R := 2) (by omega) (by norm_num) (by norm_num)).const_mul _)
                hsol.2.1
            have hae_ne : ∀ᵐ x ∂(volume.restrict (innerBall d)), ∀ᵐ y ∂(volume.restrict (unitBall d)), x ≠ y := by
              refine ae_of_all _ fun x => ?_
              rw [ae_iff]
              refine measure_mono_null (t := {x}) (fun y hy => by simpa using hy) ?_
              have : Nontrivial (Point d) := nontrivial_point (by omega)
              exact le_antisymm ((Measure.restrict_apply_le _ _).trans (by rw [measure_singleton])) bot_le
            filter_upwards [green_repr_u hd2 hsol, hdom_u.prod_right_ae, hae_ne,
              ae_restrict_mem (measurableSet_innerBall d)] with x hux hfx hne hxin
            rw [hux, abs_neg, abs_of_nonneg (mul_nonneg (cConst_pos hd2).le
              (integral_nonneg fun y => mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (abs_nonneg _))),
              ← integral_const_mul]
            have hgu_int : IntegrableOn (fun y => greenSing d x y * f y) (unitBall d) volume := by
              refine hfx.mono' (((measurable_greenSing d).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable.mul
                hsol.2.1.aestronglyMeasurable) ?_
              filter_upwards [hne, ae_restrict_mem (measurableSet_unitBall d)] with y hxy hy
              rw [Real.norm_eq_abs, abs_mul]
              have hc : |greenSing d x y| ≤ cConst d * ‖x - y‖ ^ (2 - (d : ℝ)) := by
                have := abs_greenSing_le_greenDom hd2 hxin hy hxy
                simpa [greenDom, hd_eq2] using this
              exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
            calc |∫ y in unitBall d, greenSing d x y * f y|
                ≤ ∫ y in unitBall d, |greenSing d x y * f y| := abs_integral_le_integral_abs
              _ ≤ ∫ y in unitBall d, cConst d * (‖x - y‖ ^ ((2 : ℝ) - (d : ℝ)) * |f y|) := by
                  refine integral_mono_ae hgu_int.abs (hfx.congr (ae_of_all _ fun y => by ring)) ?_
                  filter_upwards [hne, ae_restrict_mem (measurableSet_unitBall d)] with y hxy hy
                  rw [abs_mul]
                  have hc : |greenSing d x y| ≤ cConst d * ‖x - y‖ ^ (2 - (d : ℝ)) := by
                    have := abs_greenSing_le_greenDom hd2 hxin hy hxy
                    simpa [greenDom, hd_eq2] using this
                  calc |greenSing d x y| * |f y|
                      ≤ (cConst d * ‖x - y‖ ^ (2 - (d : ℝ))) * |f y| :=
                        mul_le_mul_of_nonneg_right hc (abs_nonneg _)
                    _ = cConst d * (‖x - y‖ ^ ((2 : ℝ) - (d : ℝ)) * |f y|) := by ring
          have hp_pos : (0 : ℝ) < (d : ℝ) / ((d : ℝ) - 2) := by
            have hd3r : (2 : ℝ) < (d : ℝ) := by exact_mod_cast hd3
            exact div_pos (by linarith) (by linarith)
          have hweak2 := weakLpBound_mono_ae (measurableSet_innerBall d) hp_pos hae_u hweak1
          refine weakLpBound_mono_K hweak2 ?_
          have hA_nn : 0 ≤ forcingNorm f := integral_nonneg fun _ => abs_nonneg _
          calc cConst d * (Cr2 * forcingNorm f)
              = Cu * forcingNorm f := by dsimp [Cu]; ring
            _ ≤ C * forcingNorm f := mul_le_mul_of_nonneg_right (le_max_right _ _) hA_nn
  · intro d hd2 M hM
    exact fail_strong_gradient hd2 hM

end
end MO369940

theorem OMA.solution : type_of% @OMA.S_mo_369940.main := MO369940.main_proof

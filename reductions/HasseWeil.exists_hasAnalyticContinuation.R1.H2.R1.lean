import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_R1
import Mathlib

/-!
# Entire continuation from logarithmic moments at a single point

Absolute convergence at 2 gives a disk about 3 where termwise differentiation
recovers every derivative. The remaining estimate concerns only values of
logarithmically weighted Dirichlet series at 3. It bounds the signed sums
after cancellation, without requiring bounds of the same strength for the
sums of absolute values. No continuation is assumed in either hypothesis.
-/

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R1

open Filter Topology
open scoped NNReal ENNReal

/-- A single absolute convergence estimate for the initial series. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    LSeriesSummable (fun n : ℕ => (E.LFunction n : ℂ)) 2

/-- The factorial-normalized logarithmic moments decay faster than every geometric rate. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve K) [E.IsElliptic],
    let a (n : ℕ) : ℂ := E.LFunction n
    ∀ R : ℝ≥0, ∃ C : ℝ, ∀ m : ℕ,
      ‖(m.factorial : ℂ)⁻¹ * LSeries (LSeries.logMul^[m] a) 3‖ * (R : ℝ) ^ m ≤ C

/-- A local Taylor expansion whose coefficients satisfy bounds on every radius
defines an entire extension on any connected domain of analyticity. -/
lemma extend_from_bounds (f : ℂ → ℂ) (U : Set ℂ) (hc : IsPreconnected U)
    (hf : AnalyticOnNhd ℂ f U) (z : ℂ) (hz : z ∈ U)
    (hb : ∀ R : ℝ≥0, ∃ C : ℝ, ∀ m : ℕ,
      ‖(m.factorial : ℂ)⁻¹ * iteratedDeriv m f z‖ * (R : ℝ) ^ m ≤ C) :
    ∃ g : ℂ → ℂ, (∀ w, AnalyticAt ℂ g w) ∧ Set.EqOn g f U := by
  let b (m : ℕ) := (m.factorial : ℂ)⁻¹ * iteratedDeriv m f z
  let p := FormalMultilinearSeries.ofScalars ℂ b
  have hr : p.radius = ∞ := by
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro R
    obtain ⟨C, hC⟩ := hb R
    apply p.le_radius_of_bound C
    intro m
    rw [FormalMultilinearSeries.ofScalars_norm]
    exact hC m
  have ha : AnalyticOnNhd ℂ p.sum Set.univ := by
    have h := (p.hasFPowerSeriesOnBall (by rw [hr]; exact ENNReal.zero_lt_top)).analyticOnNhd
    rwa [hr, Metric.eball_top] at h
  let g := fun w : ℂ => p.sum (w - z)
  have hg : ∀ w, AnalyticAt ℂ g w := fun w =>
    (ha (w - z) (Set.mem_univ _)).comp (f := fun x : ℂ => x - z)
      (analyticAt_id.sub analyticAt_const)
  refine ⟨g, hg, AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun w _ => hg w) hf hc hz ?_⟩
  obtain ⟨r, hrpos, hball⟩ := Metric.mem_nhds_iff.mp (hf z hz).eventually_analyticAt
  have hd : DifferentiableOn ℂ f (Metric.ball z r) :=
    fun w hw => (show AnalyticAt ℂ f w from hball hw).differentiableAt.differentiableWithinAt
  filter_upwards [Metric.ball_mem_nhds z hrpos] with w hw
  change FormalMultilinearSeries.ofScalarsSum b (w - z) = f w
  rw [FormalMultilinearSeries.ofScalars_sum_eq, ← (Complex.hasSum_taylorSeries_on_ball hd hw).tsum_eq]
  apply tsum_congr
  intro m
  simp only [b, smul_eq_mul]
  ring

theorem main : H1 → H2 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1.H2 := by
  intro h1 h2 K _ _ E _
  let a (n : ℕ) : ℂ := E.LFunction n
  have hσ : LSeries.abscissaOfAbsConv a ≤ ((2 : ℝ) : EReal) := by
    simpa using (h1 K E).abscissaOfAbsConv_le
  have hright : ∀ s : ℂ, 2 < s.re → LSeries.abscissaOfAbsConv a < (s.re : EReal) :=
    fun _ hs => hσ.trans_lt (EReal.coe_lt_coe_iff.mpr hs)
  have hf : AnalyticOnNhd ℂ (LSeries a) {s : ℂ | 2 < s.re} :=
    fun s hs => LSeries_analyticOnNhd a s (hright s hs)
  refine extend_from_bounds (LSeries a) _ (convex_halfSpace_re_gt 2).isPreconnected
    hf 3 (by change (2 : ℝ) < (3 : ℂ).re; norm_num) ?_
  intro R
  obtain ⟨C, hC⟩ := h2 K E R
  refine ⟨C, fun m => ?_⟩
  rw [LSeries_iteratedDeriv m (hright 3 (by norm_num))]
  simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] using hC m

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_R1_H2_R1

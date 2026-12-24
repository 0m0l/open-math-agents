import OMAStatements.S_mo_355755
import Mathlib

-- Credit: @marcusbuffett, #60980.
-- Source: https://mathoverflow.net/questions/355755
-- As Iosif Pinelis points out in comment 892801, the proposed lower bound fails.
open Filter MeasureTheory
open scoped Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_355755.main := by
  intro d hd z s hs _
  let : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  let radius (r : ℝ) := (‖z‖ + s) / r
  let c : ℝ := Real.sqrt Real.pi ^ d / Real.Gamma ((d : ℝ) / 2 + 1)
  have hrlim : Tendsto radius atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have hu := ENNReal.tendsto_ofReal ((hrlim.pow d).mul_const c)
  simp only [zero_pow hd.ne', zero_mul, ENNReal.ofReal_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall (fun _ => zero_le)) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hp : 0 < radius r := div_pos (by positivity) hr
  have hsub : convexHull ℝ ({0} ∪ Metric.ball (r⁻¹ • z) (s / r)) ⊆ Metric.ball 0 (radius r) := by
    refine convexHull_min (Set.union_subset (Set.singleton_subset_iff.mpr
      (Metric.mem_ball_self hp)) (Metric.ball_subset_ball' ?_)) (convex_ball 0 _)
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    dsimp [radius]
    rw [add_div, div_eq_mul_inv ‖z‖, mul_comm ‖z‖, add_comm]
  refine (measure_mono (Set.inter_subset_left.trans hsub)).trans_eq ?_
  rw [EuclideanSpace.volume_ball (Fin d), Fintype.card_fin, ← ENNReal.ofReal_pow hp.le,
    ← ENNReal.ofReal_mul (pow_nonneg hp.le _)]

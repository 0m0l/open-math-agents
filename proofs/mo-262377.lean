import OMAStatements.S_mo_262377
import Mathlib

/-!
Take G = ℚ_[2] with its norm metric and the Borel sets. It is proper, hence locally compact and
second countable, and it is not discrete since ‖2‖ = 1/2. If r ↦ μ (ball 0 r) were continuous at
1, then μ (closedBall 0 1) ≤ μ (ball 0 1), since closedBall 0 1 ⊆ ball 0 r for r > 1. But the metric
is ultrametric, so the sphere of radius 1 is open and nonempty, hence of positive measure, and
μ (closedBall 0 1) = μ (ball 0 1) + μ (sphere 0 1) with μ (ball 0 1) finite: contradiction.
-/

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_262377.main := by
  let _ : MeasurableSpace ℚ_[2] := borel ℚ_[2]
  have _ : BorelSpace ℚ_[2] := ⟨rfl⟩
  refine ⟨ℚ_[2], inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, ?_, fun g x y => dist_add_left g x y, ?_⟩
  · intro hd
    have h2 := (NormedDivisionRing.norm_eq_one_iff_ne_zero_of_discrete
      (x := ((2 : ℕ) : ℚ_[2]))).2 (Nat.cast_ne_zero.2 two_ne_zero)
    rw [Padic.norm_p] at h2
    norm_num at h2
  · intro μ hμ hc
    have hlim : Filter.Tendsto (fun r : ℝ => μ (Metric.ball 0 r)) (nhdsWithin 1 (Set.Ioi 1))
        (nhds (μ (Metric.ball 0 1))) := (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have hle : μ (Metric.closedBall 0 1) ≤ μ (Metric.ball 0 1) :=
      ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun r hr =>
        measure_mono (Metric.closedBall_subset_ball hr))
    have hfin : μ (Metric.ball (0 : ℚ_[2]) 1) ≠ ⊤ :=
      ((measure_mono Metric.ball_subset_closedBall).trans_lt
        (isCompact_closedBall (0 : ℚ_[2]) 1).measure_lt_top).ne
    have hpos : μ (Metric.sphere (0 : ℚ_[2]) 1) ≠ 0 :=
      (IsUltrametricDist.isOpen_sphere (0 : ℚ_[2]) one_ne_zero).measure_ne_zero μ ⟨1, by simp⟩
    rw [← Metric.ball_union_sphere,
      measure_union Metric.sphere_disjoint_ball.symm Metric.isClosed_sphere.measurableSet] at hle
    exact absurd hle (not_le.2 (ENNReal.lt_add_right hfin hpos))

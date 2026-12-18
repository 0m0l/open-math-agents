import OMAStatements.S_mo_373260
import Mathlib

open Filter Topology MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_373260.main := by
  intro X _ _ _ _ M
  letI : MetricSpace (ProbabilityMeasure X) :=
    TopologicalSpace.metrizableSpaceMetric (ProbabilityMeasure X)
  constructor
  · intro h
    apply IsSeqCompact.isCompact
    intro y hy
    have hx : ∀ n : ℕ, ∃ x ∈ M, dist (y n) x < 1 / ((n : ℝ) + 1) := fun n =>
      Metric.mem_closure_iff.mp (hy n) _ (by positivity)
    choose x hxM hxd using hx
    obtain ⟨ν, φ, hφ, hlim⟩ := h x hxM
    refine ⟨ν, ?_, φ, hφ, ?_⟩
    · exact mem_closure_of_tendsto hlim (Eventually.of_forall fun k => hxM (φ k))
    · apply hlim.congr_dist
      have h0 : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
      apply squeeze_zero (fun k => dist_nonneg) _ h0
      intro k
      rw [dist_comm]
      exact (hxd (φ k)).le
  · intro h μ hμ
    obtain ⟨ν, _, φ, hφ, hlim⟩ := h.tendsto_subseq (fun n => subset_closure (hμ n))
    exact ⟨ν, φ, hφ, hlim⟩

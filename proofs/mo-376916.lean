import OMAStatements.S_mo_376916
import Mathlib
-- Credit: @pankajarm

open MeasureTheory Metric

theorem OMA.solution : type_of% @OMA.S_mo_376916.main := by
  intro E _ _ _ _ _
  refine ⟨?_, ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hm : Measurable (fun t : ℝ => t • v) := (continuous_id.smul continuous_const).measurable
    refine ⟨(volume.restrict (Set.Icc (0:ℝ) 1)).map (fun t : ℝ => t • v), ⟨?_⟩, ?_⟩
    · rw [Measure.map_apply hm MeasurableSet.univ]
      simp
    · intro x
      rw [Measure.map_apply hm (measurableSet_singleton x)]
      apply le_antisymm _ (zero_le)
      calc _ ≤ volume ((fun t : ℝ => t • v) ⁻¹' {x}) := Measure.restrict_apply_le _ _
        _ = 0 := by
          apply Set.Subsingleton.measure_zero
          intro a ha b hb
          exact smul_left_injective ℝ hv (ha.trans hb.symm)
  · intro hfin μ g hg hball
    obtain ⟨R, f, hR, hfR, hfp⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := ℝ) hfin
    have hdisj : Pairwise (Function.onFun Disjoint fun n => ball (f n) (1/2)) := by
      intro m n hmn
      apply ball_disjoint_ball
      have := hfp hmn
      rw [dist_eq_norm]; linarith
    have hsub : (⋃ n, ball (f n) (1/2)) ⊆ ball (0:E) (R + 1) := by
      intro y hy
      obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hy
      rw [mem_ball, dist_eq_norm] at hn
      rw [mem_ball, dist_zero_right]
      have := hfR n
      have := norm_le_norm_add_norm_sub' y (f n)
      linarith
    have h1 : μ (⋃ n, ball (f n) (1/2)) = ⊤ := by
      rw [measure_iUnion hdisj (fun n => measurableSet_ball)]
      simp_rw [hball _ _ (by norm_num : (0:ℝ) < 1/2)]
      exact ENNReal.tsum_const_eq_top_of_ne_zero (hg _ (by norm_num)).1.ne'
    have h2 := measure_mono (μ := μ) hsub
    rw [h1, hball _ _ (by linarith)] at h2
    exact (hg _ (by linarith)).2.ne (top_le_iff.1 h2)

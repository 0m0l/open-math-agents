import OMAStatements.S_arxiv_1905_09516

-- Problem: Finiteness of topological entropy for locally compact abelian groups
-- Upstream: formal-conjectures statements/arxiv-1905.09516.lean:0 (declaration OMA.S_arxiv_1905_09516.main)
-- Credit: @joehalloweenflorida (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open Filter MeasureTheory in
open scoped Topology in
open OMA.S_arxiv_1905_09516 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1905_09516.main := by
  intro G _ _ _ _ _ _ _ μ _ φ hφ
  have hnhds : ∀ (U : CompactNeighborhoods G) (n : ℕ), cotrajectory φ U.val n ∈ 𝓝 (1 : G) := by
    intro U n
    unfold cotrajectory
    refine (Filter.biInter_finset_mem _).mpr fun i _ => ?_
    have hc : Continuous (φ^[i]) := hφ.iterate i
    have h1 : (φ^[i]) 1 = 1 := Function.iterate_fixed (map_one φ) i
    exact hc.continuousAt.preimage_mem_nhds (by rw [h1]; exact U.2.2)
  have hfin : ∀ (U : CompactNeighborhoods G) (n : ℕ), μ (cotrajectory φ U.val n) ≠ ⊤ := by
    intro U n
    refine ne_top_of_le_ne_top U.2.1.measure_lt_top.ne (measure_mono ?_)
    intro x hx
    unfold cotrajectory at hx
    simpa using Set.mem_iInter₂.mp hx 0 (by simp)
  have hmono : ∀ U V : CompactNeighborhoods G, U.val ⊆ V.val →
      localEntropy μ φ V.val ≤ localEntropy μ φ U.val := by
    intro U V hUV
    unfold localEntropy
    apply limsup_le_limsup (Eventually.of_forall fun n => ?_)
    have hsub : cotrajectory φ U.val n ⊆ cotrajectory φ V.val n := by
      unfold cotrajectory
      exact Set.iInter₂_mono fun i _ => Set.preimage_mono hUV
    have hpos : 0 < μ.real (cotrajectory φ U.val n) :=
      ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds μ (hnhds U n)).ne' (hfin U n)
    have hle : μ.real (cotrajectory φ U.val n) ≤ μ.real (cotrajectory φ V.val n) :=
      measureReal_mono hsub (hfin V n)
    have hlog := Real.log_le_log hpos hle
    have hn : (0:ℝ) < n + 1 := by positivity
    have : -Real.log (μ.real (cotrajectory φ V.val n)) / (n + 1 : ℝ) ≤
        -Real.log (μ.real (cotrajectory φ U.val n)) / (n + 1 : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) hn.le
    exact EReal.coe_le_coe_iff.mpr this
  refine ⟨hmono, fun B hB => le_antisymm ?_ ?_⟩
  · refine iSup_le fun U => ?_
    obtain ⟨V, hVB, hVU⟩ := hB U
    exact (hmono V U hVU).trans
      (le_iSup (fun V : B => localEntropy μ φ V.val.val) ⟨V, hVB⟩)
  · exact iSup_le fun V =>
      le_iSup (fun U : CompactNeighborhoods G => localEntropy μ φ U.val) V.val

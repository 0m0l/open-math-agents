import OMAStatements.S_mo_196422

/-!
Translation preserves continuity and vanishing at infinity. At the starting
point zero the process is killed immediately. From positive starting points it
survives and its translated positions approach 1 as the starting point
approaches zero from above.
-/

open OMA.S_mo_196422 Filter Set Topology
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_196422.main := by
  classical
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g
    funext x
    simp [P, X]
  · intro s t g
    funext x
    simp [P, X, add_assoc]
  · intro t g
    have ht : Tendsto (fun x : ℝ => x + t) (cocompact ℝ) (cocompact ℝ) :=
      (Homeomorph.addRight t).isClosedEmbedding.tendsto_cocompact
    exact ⟨g.continuous.comp (continuous_add_const t), (zero_at_infty g).comp ht⟩
  · intro g ε hε
    obtain ⟨δ, hδ, hg⟩ := Metric.uniformContinuous_iff.mp
      (ZeroAtInftyContinuousMap.uniformContinuous g) ε hε
    refine ⟨δ, hδ, fun t ht x => ?_⟩
    apply hg
    change dist (x + t) x < δ
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg ht.1]
    exact ht.2
  · let f : ℝ → ℝ := fun x => max (1 - |x - 1|) 0
    have hf : Continuous f := by dsimp [f]; fun_prop
    have hcompact : HasCompactSupport f := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 2)) ?_
      intro x hx
      by_contra h
      have hdist : 1 ≤ |x - 1| := by
        by_contra! hh
        have habs := abs_lt.mp hh
        exact h ⟨by linarith [habs.1], by linarith [habs.2]⟩
      exact hx (max_eq_right (sub_nonpos.mpr hdist))
    refine ⟨f, hf, hcompact, fun hcont => ?_⟩
    have hzero : killed 1 f 0 = 0 := by
      change (if ∃ u ∈ Icc (0 : ℝ) 1, X 0 u = 0 then 0 else P 1 f 0) = 0
      rw [if_pos ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [X]⟩]
    have heq : killed 1 f =ᶠ[𝓝[>] (0 : ℝ)] (fun x => f (x + 1)) := by
      filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with x hx
      have hnot : ¬ ∃ u ∈ Icc (0 : ℝ) 1, X x u = 0 := by
        rintro ⟨u, hu, he⟩
        exact (add_pos_of_pos_of_nonneg hx hu.1).ne' he
      simp only [killed, if_neg hnot]
      rfl
    have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝 0 := nhdsWithin_le_nhds
    have hlim0 : Tendsto (killed 1 f) (𝓝[>] 0) (𝓝 0) := by
      have hh := (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left hle
      simpa only [hzero] using hh
    have hlim1 : Tendsto (fun x : ℝ => f (x + 1)) (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous (fun x : ℝ => f (x + 1)) := hf.comp (continuous_add_const 1)
      have hvalue : f ((0 : ℝ) + 1) = 1 := by norm_num [f]
      have hh := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left hle
      simpa only [hvalue] using hh
    exact zero_ne_one (tendsto_nhds_unique (hlim0.congr' heq) hlim1)
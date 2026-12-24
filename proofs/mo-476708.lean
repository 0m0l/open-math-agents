import OMAStatements.S_mo_476708

open OMA.S_mo_476708

namespace OMA.P_mo_476708

open Filter Topology

lemma ext_ball (g : ℂ → ℂ)
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1 \ {0}))
    (hmem : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, g z ∈ Metric.ball (0 : ℂ) 1) :
    ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, G z ∈ Metric.ball (0 : ℂ) 1) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, G z = g z) := by
  have hb : BddAbove (norm ∘ g '' (Metric.ball (0 : ℂ) 1 \ {0})) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    have := hmem z hz
    rw [Metric.mem_ball, dist_zero_right] at this
    exact this.le
  set F := Function.update g 0 (limUnder (𝓝[≠] (0 : ℂ)) g) with hF
  have hFd : DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) :=
    Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds 0 one_pos) hg hb
  have hFg : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, F z = g z := by
    intro z hz
    exact Function.update_of_ne hz.2 _ _
  refine ⟨F, hFd, ?_, hFg⟩
  have hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, ‖F z‖ < 1 := by
    intro z hz
    rw [hFg z hz]
    have := hmem z hz
    rwa [Metric.mem_ball, dist_zero_right] at this
  have h0 : ‖F 0‖ < 1 := by
    by_contra hcon'
    have hcon : 1 ≤ ‖F 0‖ := not_lt.mp hcon'
    have hmax : IsMaxOn (norm ∘ F) (Metric.ball (0 : ℂ) 1) 0 := by
      intro z hz
      show ‖F z‖ ≤ ‖F 0‖
      by_cases hz0 : z = 0
      · rw [hz0]
      · exact (hlt z ⟨hz, hz0⟩).le.trans hcon
    have heq := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball (0 : ℂ) 1).isPreconnected Metric.isOpen_ball hFd
      (Metric.mem_ball_self one_pos) hmax
    have hhalf : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 \ {0} := by
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_ball, dist_zero_right]
        norm_num
      · norm_num
    have h1 := hlt _ hhalf
    rw [heq hhalf.1] at h1
    exact absurd hcon (not_le.mpr h1)
  intro z hz
  rw [Metric.mem_ball, dist_zero_right]
  by_cases hz0 : z = 0
  · rw [hz0]; exact h0
  · exact hlt z ⟨hz, hz0⟩

lemma not_ext_univ :
    ¬ (∀ g : ℂ → ℂ,
        DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1 \ {0}) →
        (∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, g z ∈ (Set.univ : Set ℂ)) →
        ∃ G : ℂ → ℂ,
          DifferentiableOn ℂ G (Metric.ball (0 : ℂ) 1) ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1, G z ∈ (Set.univ : Set ℂ)) ∧
          (∀ z ∈ Metric.ball (0 : ℂ) 1 \ {0}, G z = g z)) := by
  intro h
  have hd : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) (Metric.ball (0 : ℂ) 1 \ {0}) := by
    intro z hz
    exact (differentiableAt_inv hz.2).differentiableWithinAt
  obtain ⟨G, hG, -, hGeq⟩ := h (fun z => z⁻¹) hd (fun _ _ => Set.mem_univ _)
  have hcont : ContinuousAt G 0 :=
    (hG.differentiableAt (Metric.ball_mem_nhds 0 one_pos)).continuousAt
  have ht : Tendsto (fun z : ℂ => z * G z) (𝓝[≠] 0) (𝓝 0) := by
    have h2 : Tendsto (fun z : ℂ => z * G z) (𝓝 0) (𝓝 (0 * G 0)) :=
      tendsto_id.mul hcont.tendsto
    rw [zero_mul] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  have hev : (fun z : ℂ => z * G z) =ᶠ[𝓝[≠] 0] fun _ => (1 : ℂ) := by
    have hball : Metric.ball (0 : ℂ) 1 ∈ 𝓝[≠] (0 : ℂ) :=
      nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 one_pos)
    filter_upwards [hball, self_mem_nhdsWithin] with z hz hz0
    rw [hGeq z ⟨hz, hz0⟩]
    exact mul_inv_cancel₀ hz0
  have ht1 : Tendsto (fun _ : ℂ => (1 : ℂ)) (𝓝[≠] 0) (𝓝 0) := ht.congr' hev
  have := tendsto_nhds_unique tendsto_const_nhds ht1
  exact one_ne_zero this

end OMA.P_mo_476708

theorem OMA.solution : type_of% @OMA.S_mo_476708.main := by
  intro Ext
  refine ⟨⟨Homeomorph.unitBall.symm.trans (Homeomorph.Set.univ ℂ).symm⟩, ?_, ?_⟩
  · intro g hg hmem
    exact OMA.P_mo_476708.ext_ball g hg hmem
  · exact OMA.P_mo_476708.not_ext_univ

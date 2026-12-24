import OMAStatements.S_mo_76888
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_76888.main := by
  refine ⟨⟨1, 0, ?_⟩, ?_⟩
  · intro d hd ⟨w, hw⟩
    have hd0 : d * Real.pi = Real.pi ∨ d * Real.pi = -Real.pi := by
      rcases hd with rfl | rfl <;> simp
    have hf : ∀ t : ℝ, OMA.S_mo_76888.wave 1 0 (d * t) = Complex.exp (((d * t : ℝ) : ℂ) * Complex.I) := by
      intro t; simp [OMA.S_mo_76888.wave]
    have hshift : ∀ t : ℝ, OMA.S_mo_76888.wave 1 0 (d * (t + Real.pi)) =
        - OMA.S_mo_76888.wave 1 0 (d * t) := by
      intro t
      rw [hf, hf, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
      rcases hd0 with h | h
      · rw [h]; simp [Complex.exp_pi_mul_I]
      · rw [h]; simp [Complex.exp_neg, Complex.exp_pi_mul_I]
    have h2 : Tendsto (fun t : ℝ => OMA.S_mo_76888.wave 1 0 (d * (t + Real.pi))) atTop (𝓝 w) :=
      hw.comp (tendsto_atTop_add_const_right _ _ tendsto_id)
    simp only [hshift] at h2
    have h3 : Tendsto (fun t : ℝ => OMA.S_mo_76888.wave 1 0 (d * t)) atTop (𝓝 (-w)) := by
      simpa using h2.neg
    have hww : w = -w := tendsto_nhds_unique hw h3
    have hw0 : w = 0 := by linear_combination hww / 2
    have hn : Tendsto (fun t : ℝ => ‖OMA.S_mo_76888.wave 1 0 (d * t)‖) atTop (𝓝 ‖w‖) := hw.norm
    have hone : ∀ t : ℝ, ‖OMA.S_mo_76888.wave 1 0 (d * t)‖ = 1 := by
      intro t; rw [hf]; exact Complex.norm_exp_ofReal_mul_I _
    simp only [hone] at hn
    have := tendsto_nhds_unique tendsto_const_nhds hn
    rw [hw0, norm_zero] at this
    exact one_ne_zero this
  · intro E _ _ U l _
    let S : Set (E × E → ℂ) := Set.pi Set.univ (fun p => Metric.closedBall 0 (‖p.1‖ * ‖p.2‖))
    have hS : IsCompact S := isCompact_univ_pi (fun p => isCompact_closedBall _ _)
    have hle : map (fun t (p : E × E) => inner ℂ p.1 (U t p.2)) l ≤ 𝓟 S := by
      rw [le_principal_iff, mem_map]
      refine univ_mem' (fun t => ?_)
      simp only [Set.mem_preimage, S, Set.mem_pi, Set.mem_univ, true_implies, Metric.mem_closedBall,
        dist_zero_right]
      intro p
      calc ‖inner ℂ p.1 (U t p.2)‖ ≤ ‖p.1‖ * ‖U t p.2‖ := norm_inner_le_norm _ _
        _ = ‖p.1‖ * ‖p.2‖ := by rw [LinearIsometryEquiv.norm_map]
    obtain ⟨w, -, hw⟩ := hS.exists_clusterPt hle
    exact ⟨w, hw⟩

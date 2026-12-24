import OMAStatements.S_mo_76888

open OMA.S_mo_76888

open Filter Topology Complex
open scoped Real

lemma k (s : ℝ) : wave 1 0 s = exp (s * I) := by
  simp [wave]

lemma s (d t : ℝ) (hd : d = 1 ∨ d = -1) :
    exp (((d * (t + π) : ℝ) : ℂ) * I)
      = - exp (((d * t : ℝ) : ℂ) * I) := by
  have h : (((d * (t + π) : ℝ) : ℂ) * I)
      = ((d * t : ℝ) : ℂ) * I + (d : ℂ) * (π * I) := by
    push_cast; ring
  rw [h, exp_add]
  rcases hd with rfl | rfl
  · simp [exp_pi_mul_I]
  · have : ((-1 : ℝ) : ℂ) * (π * I) = -(π * I) := by push_cast; ring
    rw [this, exp_neg, exp_pi_mul_I]
    simp

lemma part1 : ∃ h k : ℝ, ∀ d : ℝ, (d = 1 ∨ d = -1) →
    ¬ ∃ w : ℂ, Tendsto (fun t : ℝ => wave h k (d*t)) atTop (𝓝 w) := by
  refine ⟨1, 0, fun d hd => ?_⟩
  rintro ⟨w, hw⟩
  simp only [k] at hw
  have h2 : Tendsto (fun t : ℝ => exp (((d * (t + π) : ℝ) : ℂ) * I))
      atTop (𝓝 w) :=
    hw.comp (Filter.tendsto_atTop_add_const_right atTop π tendsto_id)
  simp only [s d _ hd] at h2
  have h3 : Tendsto (fun t : ℝ => exp (((d * t : ℝ) : ℂ) * I)) atTop (𝓝 (-w)) := by
    simpa using h2.neg
  have hww : w = -w := tendsto_nhds_unique hw h3
  have hn : Tendsto (fun t : ℝ => ‖exp (((d * t : ℝ) : ℂ) * I)‖) atTop (𝓝 ‖w‖) :=
    hw.norm
  simp only [norm_exp_ofReal_mul_I] at hn
  have h1 : ‖w‖ = 1 := tendsto_nhds_unique hn tendsto_const_nhds
  have w0 : w = 0 := by
    have : (2 : ℂ) * w = 0 := by linear_combination hww
    simpa using this
  rw [w0] at h1
  simp at h1

lemma part2 (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] (U : ℝ → E ≃ₗᵢ[ℂ] E)
    (l : Filter ℝ) [l.NeBot] :
    ∃ w : E × E → ℂ, ClusterPt w (map (fun t (p : E × E) => inner ℂ p.1 (U t p.2)) l) := by
  set K : Set (E × E → ℂ) :=
    Set.pi Set.univ (fun p : E × E => Metric.closedBall (0 : ℂ) (‖p.1‖ * ‖p.2‖)) with hKdef
  have hc : IsCompact K := isCompact_univ_pi (fun p => isCompact_closedBall _ _)
  have hK : ∀ t, (fun (p : E × E) => inner ℂ p.1 (U t p.2)) ∈ K := by
    intro t p _
    simp only [Metric.mem_closedBall, dist_zero_right]
    calc ‖inner ℂ p.1 (U t p.2)‖ ≤ ‖p.1‖ * ‖U t p.2‖ := norm_inner_le_norm (𝕜 := ℂ) _ _
      _ = ‖p.1‖ * ‖p.2‖ := by rw [LinearIsometryEquiv.norm_map]
  obtain ⟨w, -, hw⟩ := hc.exists_clusterPt
    (f := map (fun t (p : E × E) => inner ℂ p.1 (U t p.2)) l)
    (le_principal_iff.mpr (Filter.mem_map.mpr (Filter.univ_mem' fun t => hK t)))
  exact ⟨w, hw⟩

theorem OMA.solution : type_of% @OMA.S_mo_76888.main := ⟨part1, fun E _ _ U l _ => part2 E U l⟩
